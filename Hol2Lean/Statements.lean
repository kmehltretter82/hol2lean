import Hol2Lean.Meaning
import Hol2Lean.HOL4
import Hol2Lean.Generate

/- Translate a proof-free HOL4 export. HOL4's facts about its definitions
   become theorems and need a proof here. Other statements become
   propositions, so an unproved one cannot be used as a fact. In both cases
   the kernel checks that the emitted text means what the source term means. -/
namespace Hol2Lean.Statements
open Lean Elab Command

deriving instance ToExpr for Hol2Lean.Ty
deriving instance ToExpr for Hol2Lean.Var
deriving instance ToExpr for Hol2Lean.Term

structure Export where
  article : String
  names : String
  schemes : String

/-- Lean names for the source type operators and constants. A constant named
    `uninterpreted` can be read but has no meaning. -/
structure Symbols where
  schemes : String
  operators : List (String × Nat × String)
  constants : List (String × String)
  /-- Optional shared Lean parameter for the whole interpretation. -/
  model : Option Name := none

/-- The symbols of several exports. -/
def symbols (exports : List Export) (operators : List (String × Nat × String))
    (constants : List (String × String)) : Symbols where
  schemes := "\n".intercalate (exports.flatMap (·.schemes.splitOn "\n")).eraseDups
  operators; constants

/-- Type schemes of the constants that the reader knows without a signature. -/
private def builtins : List Hol2Lean.Term :=
  let a := Ty.param "'a"
  let l := Ty.list a
  [.const "=" (.fn a (.fn a .bool)), .const "HOL4.bool.T" .bool, .const "HOL4.bool.!" (.fn (.fn a .bool) .bool),
   .const "HOL4.bool./\\\\" (.fn .bool (.fn .bool .bool)), .const "HOL4.min.==>" (.fn .bool (.fn .bool .bool)),
   .const "HOL4.list.NIL" l, .const "HOL4.list.CONS" (.fn a (.fn l l)),
   .const "HOL4.list.APPEND" (.fn l (.fn l l)), .const "HOL4.list.REVERSE" (.fn l l)]

def nameOf : Hol2Lean.Term → String
  | .const n _ | .declared n .. => n
  | _ => ""

structure Table where
  /-- Namespace of the generated declarations. -/
  space : Name
  interp : Render.Interpretation
  constants : List Hol2Lean.Term
  model : Option Name := none

/-- All generated declarations except the source term use the same model.
    The innermost binder is the model unless other binders intervene. -/
def Table.applyModel (T : Table) (e : Expr) (depth : Nat := 0) : Expr :=
  if T.model.isSome then mkApp e (mkBVar depth) else e

def Table.ref (T : Table) (n : Name) (depth : Nat := 0) : Expr :=
  T.applyModel (mkConst (T.space ++ n)) depth

def Table.lambda (T : Table) (body : Expr) : Expr :=
  match T.model with
  | none => body
  | some n => mkLambda `model .default (mkConst n) body

def Table.forallModel (T : Table) (body : Expr) : Expr :=
  match T.model with
  | none => body
  | some n => mkForall `model .default (mkConst n) body

def Symbols.table (s : Symbols) (space : Name) : Check Table := do
  let used := (s.schemes.splitOn "\n").map fun l => (l.splitOn "\t").headD ""
  let interp ← HOL4.interpretation s.schemes s.operators (s.constants.filter (used.contains ·.1))
  let declared := interp.constants.filter (·.2.2 != "uninterpreted")
  let binders := s.model.elim "" fun n => s!" (model : {n})"
  return {space, model := s.model, interp := {interp with binders}, constants := builtins.filter (used.contains <| nameOf ·) ++ declared.map fun (n, t, _) => .declared n t t}

private def find (T : Table) (n : String) : Check (Nat × Ty) :=
  match T.constants.findIdx? (nameOf · == n) with
  | some k => return (k, (T.constants[k]!).ty)
  | none => throw s!"no meaning for {n}"

def checkedAxioms (n : Name) : CommandElabM (List String) := do
  let deps ← liftCoreM (collectAxioms n)
  for a in deps do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses {a}"
  return (deps.toList.map toString).mergeSort

private def onlyStandardAxioms (n : Name) : CommandElabM Unit := do
  discard <| checkedAxioms n

theorem iteInhabited {p : Prop} [Decidable p] {a b : Type} (x : Nonempty a) (y : Nonempty b) :
    Nonempty (if p then a else b) := by
  split <;> assumption

/- Comparing several hundred names pairwise can take the kernel gigabytes.
   Give each name a number below `m` and tick it off in a bit mask. -/
def key (m : Nat) (cs : List Char) : Nat := cs.foldl (fun n c => (n * 257 + c.toNat) % m) 0

def fresh : List Nat → Nat → Bool
  | [], _ => true
  | k :: ks, seen => !seen.testBit k && fresh ks (seen ||| 1 <<< k)

theorem freshNodup : ∀ {ks seen}, fresh ks seen = true → ks.Nodup ∧ ∀ k ∈ ks, seen.testBit k = false
  | [], _, _ => ⟨.nil, nofun⟩
  | k :: ks, seen, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨nd, out⟩ := freshNodup h.2
    have bits (j) (mem : j ∈ ks) : seen.testBit j = false ∧ (1 <<< k).testBit j = false := by
      simpa only [Nat.testBit_or, Bool.or_eq_false_iff] using out j mem
    refine ⟨List.nodup_cons.mpr ⟨fun mem => ?_, nd⟩, fun j mem => ?_⟩
    · have := (bits k mem).2
      simp at this
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact h.1
      · exact (bits j mem).1

theorem distinctNames (m : Nat) (names : List (List Char)) (h : fresh (names.map (key m)) 0 = true) :
    (names.map String.ofList).Nodup :=
  List.pairwise_map.mpr <| (List.pairwise_map.mp (freshNodup h).1).imp fun ne e =>
    ne (congrArg (key m) (by simpa using congrArg String.toList e))

/-- Define the type operators, one `Constant` for each symbol, and the table.
    The generated names are `ops`, `d0`, `c0`, `m0`, ..., `table`, `distinct`. -/
def defineTable (s : Symbols) : CommandElabM Unit := do
  let space ← getCurrNamespace
  let T ← ofExcept (s.table space)
  let arms (k : Nat) (args : String) := String.join <| (s.operators.filter fun (_, j, _) => j == k || (j == 1 && k == 2)).map
    fun (n, j, t) => s!"if n = {repr n} then {t}{if j == 0 then "" else if j == 1 then " a" else args} else "
  elaborateDeclarations #[s!"def ops{T.interp.binders} : Meaning.Operators where
  named := fun n => {arms 0 ""}Unit
  binary := fun n a b => {arms 2 " a b"}Unit
  ternary := fun n a b c => {arms 3 " a b c"}Unit
  named_inhabited := by intro n; repeat' first | apply Hol2Lean.Statements.iteInhabited | infer_instance
  binary_inhabited := by intro n a b _ _; repeat' first | apply Hol2Lean.Statements.iteInhabited | infer_instance
  ternary_inhabited := by intro n a b c _ _ _; repeat' first | apply Hol2Lean.Statements.iteInhabited | infer_instance"]
  let O := T.ref `ops
  let C := mkApp (mkConst ``Meaning.Constant) O
  let mut cs := #[]
  for t in T.constants, k in [0:T.constants.length] do
    elaborateDeclarations #[← ofExcept (Render.definition {name := nameOf t, id := k, body := t} T.interp)]
    let d ← getConstInfo (space ++ .mkSimple s!"d{k}")
    let params := t.ty.vars.flatMap fun n => [mkApp (mkBVar 1) (toExpr n), mkApp (mkBVar 0) (toExpr n)]
    let δ := mkForall `n .default (mkConst ``String) (mkSort 1)
    let inhabited := mkForall `n .default (mkConst ``String)
      (mkApp (mkConst ``Nonempty [1]) (mkApp (mkBVar 1) (mkBVar 0)))
    let value := mkLambda `types .default δ <| mkLambda `inhabited .default inhabited <|
      mkAppN (T.applyModel (mkConst d.name (d.levelParams.map fun _ => .zero)) 2) params.toArray
    let c := space ++ .mkSimple s!"c{k}"
    liftCoreM <| addDecl (.defnDecl {
      name := c, levelParams := [], type := T.forallModel C, hints := .abbrev, safety := .safe
      value := T.lambda <| mkApp4 (mkConst ``Meaning.Constant.mk) O (toExpr (nameOf t)) (toExpr t.ty) value })
    cs := cs.push (T.applyModel (mkConst c))
  let nil := mkApp (mkConst ``List.nil [1]) C
  let cons (c l : Expr) := mkApp3 (mkConst ``List.cons [1]) C c l
  let tails := cs.foldr (fun c ls => cons c ls.head! :: ls) [nil]
  let table := space ++ `table
  liftCoreM <| addDecl (.defnDecl {
    name := table, levelParams := [], type := T.forallModel (mkApp (mkConst ``List [1]) C), value := T.lambda tails.head!
    hints := .abbrev, safety := .safe })
  for c in cs, k in [0:cs.size] do
    let mut proof := mkApp3 (mkConst ``List.Mem.head [1]) C c tails[k + 1]!
    for j in (List.range k).reverse do
      proof := mkAppN (mkConst ``List.Mem.tail [1]) #[C, c, cs[j]!, tails[j + 1]!, proof]
    liftCoreM <| addDecl (.thmDecl {
      name := space ++ .mkSimple s!"m{k}", levelParams := [], value := T.lambda proof
      type := T.forallModel <| mkApp5 (mkConst ``Membership.mem [1, 1]) C (mkApp (mkConst ``List [1]) C)
        (mkApp (mkConst ``List.instMembership [1]) C) (T.ref `table) c })
  -- No name has two meanings. Search for a modulus that separates the names.
  let names := T.constants.map fun t => (nameOf t).toList
  let some m := (List.range 1000).map (names.length ^ 2 + 1 + ·) |>.find? fun m => fresh (names.map (key m)) 0
    | throwError "duplicate name in the symbol table"
  let tableNames := mkApp4 (mkConst ``List.map [1, 0]) C (mkConst ``String)
    (mkApp (mkConst ``Meaning.Constant.name) O) (T.ref `table)
  liftCoreM <| addDecl (.thmDecl {
    name := space ++ `distinct, levelParams := []
    type := T.forallModel (mkApp2 (mkConst ``List.Nodup [0]) (mkConst ``String) tableNames)
    value := T.lambda <| mkApp3 (mkConst ``distinctNames) (toExpr m) (toExpr names)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)) })
  if (← get).messages.hasErrors then throwError "the symbol table does not type-check"
  onlyStandardAxioms table

/- This compiler and the renderer may both be wrong. The kernel compares the
   typed code with the source term and its value with the emitted type. -/

private def index (t : Ty) : List Ty → Nat → Check Expr
  | [], _ => throw "unbound index"
  | _ :: Γ, 0 => return mkApp2 (mkConst ``Meaning.Index.here) (toExpr t) (toExpr Γ)
  | a :: Γ, k + 1 => return mkApp4 (mkConst ``Meaning.Index.there) (toExpr Γ) (toExpr t) (toExpr a) (← index t Γ k)

private def reify (T : Table) (Γ : List Ty) : Hol2Lean.Term → Check Expr
  | .free x => return mkAppN (mkConst ``Meaning.Code.free) (pre ++ #[toExpr x])
  | .bound k a => return mkAppN (mkConst ``Meaning.Code.bound) (pre ++ #[toExpr a, ← index a Γ k])
  | .const n a => constant ``Meaning.Code.builtin n a
  | .declared n _ a => constant ``Meaning.Code.declared n a
  | .app f x => do
    let .fn a b := f.ty | throw "expected a function"
    return mkAppN (mkConst ``Meaning.Code.app) (pre ++ #[toExpr a, toExpr b, ← reify T Γ f, ← reify T Γ x])
  | .lam a t => return mkAppN (mkConst ``Meaning.Code.lam) (pre ++ #[toExpr t.ty, toExpr a, ← reify T (a :: Γ) t])
  | .defined .. => throw "expected an export without definitions"
where
  pre := #[T.ref `ops, T.ref `table, toExpr Γ]
  constant (rule : Name) (n : String) (a : Ty) : Check Expr := do
    let (k, scheme) ← find T n
    let part (s : String) := T.ref (.mkSimple s!"{s}{k}")
    return mkAppN (mkConst rule) (pre ++ #[part "c", part "m", toExpr (← scheme.instanceArgs a)])

/-- Arguments of an emitted statement at a valuation: its type parameters,
    their inhabitants and its free variables. -/
private def arguments (T : Table) (s : Seq) : Array Expr :=
  let O := T.ref `ops 1
  let v := mkBVar 0
  let model := if T.model.isSome then #[mkBVar 1] else #[]
  model ++ (s.params.toArray.flatMap fun n =>
    #[mkApp3 (mkConst ``Meaning.Valuation.types) O v (toExpr n),
      mkApp3 (mkConst ``Meaning.Valuation.inhabited) O v (toExpr n)]) ++
  s.vars.toArray.map fun x => mkApp3 (mkConst ``Meaning.Valuation.free) O v (toExpr x)

private def instantiate : Expr → Expr → Check Expr
  | .forallE _ _ body _, a => return body.instantiate1 a
  | _, _ => throw "expected another argument in the emitted statement"

/-- Certify the emitted statement `type`. Adds `n.source`, the term HOL4
    exported, and `n.means`. A proof of the statement also gives `n.holds`. -/
private def certify (T : Table) (n : Name) (s : Seq) (type : Expr) (proof : Option Expr) : CommandElabM Unit := do
  unless s.hyps.isEmpty do throwError "expected no hypotheses in {n}"
  let args := arguments T s
  let valuation := mkApp (mkConst ``Meaning.Valuation) (T.ref `ops)
  let predicate := mkLambda `v .default valuation (← ofExcept (args.foldlM instantiate type))
  let source := n ++ `source
  let pre := #[T.ref `ops, T.ref `table]
  let claim := #[mkConst source, predicate]
  -- Background checking would report a wrong certificate only after the fact.
  liftCoreM <| withOptions (·.setBool `Elab.async false) do
    addDecl (.defnDecl {
      name := source, levelParams := [], type := mkConst ``Hol2Lean.Term, value := toExpr s.goal
      hints := .abbrev, safety := .safe })
    addDecl (.thmDecl {
      name := n ++ `means, levelParams := []
      type := T.forallModel <| mkAppN (mkConst ``Meaning.Means) (pre ++ claim)
      value := T.lambda <| mkAppN (mkConst ``Meaning.Code.means) (pre.push (← ofExcept (reify T [] s.goal))) })
    if let some p := proof then
      addDecl (.thmDecl {
        name := n ++ `holds, levelParams := []
        type := T.forallModel <| mkAppN (mkConst ``Meaning.Holds) (pre.push (mkConst source))
        value := T.lambda <| mkAppN (mkConst ``Meaning.Means.holds)
          (pre ++ claim ++ #[T.applyModel (mkConst (n ++ `means)), mkLambda `v .default valuation (mkAppN p args)]) })

/-- Each exported sequent with its HOL4 name, in order. -/
def Export.read (x : Export) (T : Table) : Check (List (String × Seq)) := do
  let m ← readArticle x.article [] T.interp.vocabulary
  let names := (x.names.splitOn "\n").filter (!·.isEmpty)
  unless m.exports.size == names.length do throw "expected one name per export"
  unless m.nodes.all (fun n => n.rule matches .external _) do throw "expected an export without proofs"
  return names.zip (m.exports.toList.map (·.proof.seq))

private def zero (i : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams i.levelParams (i.levelParams.map fun _ => .zero)

/-- Prove every statement in the export, or fail. `proofs` gives tactics by
    HOL4 name and may cover more than the export. The statement always comes from the article. -/
def proveAll (x : Export) (T : Table) (proofs : List (String × String)) (skip : List String := []) :
    CommandElabM Unit := do
  let all ← ofExcept (x.read T)
  for n in skip do
    unless all.any (·.1 == n) do throwError "no exported statement named {n}"
  for (n, s) in all do
    if skip.contains n then continue
    let some proof := proofs.lookup n | throwError "missing proof of {n}"
    try elaborateDeclarations #[s!"theorem {n}{← ofExcept (Render.signature s T.interp)} := by\n  {proof}"]
    catch e => throwError "{n}: {e.toMessageData}"
    if (← get).messages.hasErrors then throwError "the proof of {n} failed"
    let name := (← getCurrNamespace) ++ n.toName
    let info ← getConstInfo name
    certify T name s (zero info info.type) (some (zero info (mkConst name (info.levelParams.map .param))))
    onlyStandardAxioms (name ++ `holds)

/-- Heads of the left-hand sides of a fact's equations. -/
partial def heads : Hol2Lean.Term → List String
  | .app (.const "HOL4.bool.!" _) (.lam _ t) => heads t
  | .app (.app (.const "HOL4.bool./\\\\" _) a) b => heads a ++ heads b
  | .app (.app (.const "=" _) l) _ => [head l]
  | _ => []
where
  head : Hol2Lean.Term → String
    | .app f _ => head f
    | t => nameOf t

def mentions (n : String) : Hol2Lean.Term → Bool
  | .app f x => mentions n f || mentions n x
  | .lam _ t => mentions n t
  | t => nameOf t == n

/-- Define each statement as a closed proposition without claiming it. The
    temporary theorem only elaborates the type and is discarded. -/
def stateAll (x : Export) (T : Table) (skip : List String := []) : CommandElabM Unit := do
  for (n, s) in ← ofExcept (x.read T) do
    if skip.contains n then continue
    let name := (← getCurrNamespace) ++ n.toName
    let saved ← get
    elaborateDeclarations #[s!"theorem {n}{← ofExcept (Render.signature s T.interp)} := sorry"]
    let some info := (← getEnv).find? name | throwError "the statement {n} does not type-check"
    if (← get).messages.hasErrors then throwError "the statement {n} does not type-check"
    set saved
    liftCoreM <| addDecl (.defnDecl {
      name, levelParams := info.levelParams, type := .sort .zero, value := info.type
      hints := .abbrev, safety := .safe })
    certify T name s (zero info info.type) none
    onlyStandardAxioms (name ++ `means)

end Hol2Lean.Statements
