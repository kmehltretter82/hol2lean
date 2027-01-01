import Hol2Lean.Statements
import Hol2Lean.Datatype

/- Synthesis from proof-free HOL4 articles. Generated commands are candidates.
   Prove the original equations and induction principles under a new table
   before using the candidates as an interpretation. -/
namespace Hol2Lean.Definitions
open Statements

private def spine : Term → Term × List Term
  | .app f x => let (h, xs) := spine f; (h, xs ++ [x])
  | t => (t, [])

private def symbol : Term → String
  | .declared n .. | .const n _ => n
  | _ => ""

private def occurrences : Term → List String
  | .app f x => (occurrences f ++ occurrences x).eraseDups
  | .lam _ b => occurrences b
  | .declared n .. => [n]
  | _ => []

private def conjuncts : Term → List Term
  | .app (.app (.const "HOL4.bool./\\\\" _) l) r => conjuncts l ++ conjuncts r
  | t => [t]

private def strip : Term → Nat × Term
  | .app (.const "HOL4.bool.!" _) (.lam _ t) => let (n, b) := strip t; (n+1, b)
  | t => (0, t)

private def domains : Ty → List Ty
  | .fn a b => a :: domains b
  | _ => []

private def args (n : Nat) (stem : String := "x") : List String :=
  (List.range n).map fun i => s!"{stem}{i}"

private def localName (n : String) : Check String := do
  let s := (n.splitOn ".").getLast!
  unless !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') do
    throw s!"expected an identifier, got {n}"
  return s

structure Config where
  /-- The source theory, e.g. HOL4.holSyntax. -/
  theory : String
  /-- Library symbols only. Local symbols are derived from the signature. -/
  base : Symbols
  datatypes : List String
  /-- Case combinators of already translated theories, in branch order. -/
  importedCases : List (String × List String) := []
  /-- For exports without termination facts, a Lean measure on x0, x1, ...
      by local constant name. Lean must still prove every decrease. -/
  measures : List (String × String) := []
  aliases : List (String × String) := []
  internal : List String := []
  /-- Equations which intentionally leave some patterns unspecified. -/
  incomplete : List String := []
  /-- Use a specification with Hilbert choice, instead of an equation. -/
  specifications : List String := []
  /-- Supplemental decreasing tactics, indexed by source fact. -/
  decreasing : List (String × String) := []
  /-- Shared decreasing tactics keyed by constants in the exported measure. -/
  measureTactics : List (String × String) := []

structure Candidate where
  fact : String
  name : String
  code : String
  deps : List String
  proof : String
  measure : Option String := none
  partners : List String := []
  deriving Inhabited

structure Plan where
  symbols : Symbols
  types : Array String
  datatypes : List Datatype
  /-- Constructor symbols paired with their HOL4 datatype names. -/
  constructors : List (String × String)
  defs : List Candidate

private def target (i : Render.Interpretation) (n : String) : Check String := do
  let some (_, v) := i.constants.lookup n | throw s!"no interpretation of {n}"
  return v

/-- Infer the constructors and their order from the left sides of case equations. -/
private def datatype (i : Render.Interpretation) (fact : Seq) (stem : String) :
    Check (Datatype × List (String × String) × Array String) := do
  let c : Render.Context := {types := [], vars := [], hyps := [], interp := i}
  let mut ctors := []
  let mut cases := ""
  let mut ty := ""
  let mut branches := ""
  let mut witness := ""
  for part in conjuncts fact.goal do
    let (lhs, _) ← (strip part).2.sides
    let (hd, pat :: _) := spine lhs | throw "missing case scrutinee"
    let (ctor, xs) := spine pat
    let .named src := pat.ty | throw "expected a monomorphic datatype"
    let some (0, dest) := i.operators.lookup src | throw s!"missing type {src}"
    let n ← localName (symbol ctor)
    let caseFn ← target i (symbol hd)
    unless ty.isEmpty || (ty == dest && cases == caseFn) do throw s!"inconsistent case equations for {stem}"
    cases := caseFn
    ty := dest
    unless ctor.ty.vars.isEmpty do throw s!"polymorphic constructor {n}"
    let fields := domains ctor.ty
    unless fields.length == xs.length do throw s!"unsaturated constructor {n}"
    branches := branches ++ s!"\n  | {n} : {← Render.ty c ctor.ty}"
    if witness.isEmpty && !fields.contains pat.ty then
      witness := "." ++ n ++ String.join (fields.map fun _ => " (Classical.choice inferInstance)")
    ctors := ctors ++ [(symbol ctor, dest ++ "." ++ n)]
  if witness.isEmpty then throw s!"no base constructor for {stem}"
  return (⟨stem, ty, cases, ctors.length⟩, ctors, #[
    s!"inductive {ty} where{branches}",
    s!"noncomputable instance : Nonempty {ty} := ⟨{witness}⟩"])

private partial def pattern (c : Render.Context) (depth : Nat) : Term → Check String
  | .free x => Render.term c depth (.free x)
  | .bound i t => Render.term c depth (.bound i t)
  | .const "HOL4.list.NIL" _ => return "[]"
  | .const "HOL4.list.CONS" _ => return "List.cons"
  | .declared "HOL4.pair.," .. => return "Prod.mk"
  | .declared "HOL4.one.one" .. => return "Unit.unit"
  | .declared n .. => target c.interp n
  | t@(.app ..) => do
    let (h,xs) := spine t
    let vs ← xs.mapM (pattern c depth)
    return s!"({← pattern c depth h} {" ".intercalate vs})"
  | _ => throw "unsupported equation pattern"

private def lambdas : Term → List Ty × Term
  | .lam a t => let (xs, b) := lambdas t; (a :: xs, b)
  | t => ([], t)

-- Contract (fun a b => k) x y where x and y are outer bound variables.
private def project (a b depth : Nat) : Term → Term
  | .bound j t =>
    if j < depth then .bound j t else
    .bound (if j == depth then b+depth else if j == depth+1 then a+depth else j-2) t
  | .lam t k => .lam t (project a b (depth+1) k)
  | .app f x => .app (project a b depth f) (project a b depth x)
  | t => t

/-- Case combinators hide the subterms needed by the termination checker.
    Expose matches at the head of a recursive body. The source certificate
    still uses the original combinators. Return the positions of outer
    binders to split when proving the original equation. -/
private partial def body (c : Render.Context) (ctors : List (String × List String))
    (depth : Nat) (t : Term) (outer : Nat) : Check (String × List Nat) := do
  let (hd, xs) := spine t
  if let (.declared "HOL4.bool.COND" .., [p,a,b]) := (hd, xs) then
    let (yes, left) ← body c ctors depth a outer
    let (no, right) ← body c ctors depth b outer
    return (s!"({← Render.term c depth hd} {← Render.term c depth p} {yes} {no})", left ++ right)
  if let (.declared "HOL4.pair.pair_CASE" ..,
          [.app (.app (.declared "HOL4.pair.," ..) a) b, .lam _ (.lam _ k)]) := (hd, xs) then
    if let (.bound u _, .bound v _) := (a,b) then
      return ← body c ctors depth (project u v 0 k) outer
  if let some pats := ctors.lookup (symbol hd) then
    let x :: fs := xs | throw "missing case argument"
    -- Only expose cases on the original arguments. Nested pattern
    -- variables need no further reduction to justify a call on a child.
    let .bound j _ := x | return (← Render.term c depth t, [])
    if j + outer < depth then return (← Render.term c depth t, [])
    let mut splits := [depth - 1 - j]
    unless pats.length == fs.length do throw "unsaturated case"
    let mut arms := ""
    for pat in pats, f in fs do
      let (fields, b) := lambdas f
      let vs := String.join ((List.range fields.length).map fun j => s!" _b{depth+j}")
      let (rhs, more) ← body c ctors (depth+fields.length) b outer
      splits := splits ++ more
      arms := arms ++ s!" | {pat}{vs} => {rhs}"
    return (s!"(match e{depth} : {← Render.term c depth x} with{arms})", splits.eraseDups)
  return (← Render.term c depth t, [])

/-- Accept just the two natural-number measures used by this exporter. -/
def measure (goal : Term) : Check Term := do
  let .app (.app (.const "HOL4.bool./\\\\" _) (.app (.declared "HOL4.relation.WF" ..) r)) _ := goal
    | throw "expected WF and termination conditions"
  match r with
  | .app (.declared "HOL4.prim_rec.measure" ..) f
  | .app (.app (.declared "HOL4.relation.inv_image" ..) (.declared "HOL4.prim_rec.<" ..)) f => return f
  | _ => throw "unsupported well-founded relation"

private def equationGroup (cfg : Config) (i : Render.Interpretation)
    (ctors : List (String × List String)) (n : String) (s : Seq) (wf : Option Seq)
    (parts : List Term) (isMutual : Bool) : Check Candidate := do
  let some first := parts.head? | throw "no equations"
  let (lhs, _) ← (strip first).2.sides
  let types := (spine lhs).1.ty.vars
  let c := {Render.context s with interp := i, types}
  let mut clauses := ""
  let mut hd := default
  let mut arity := 0
  let mut splits := []
  for part in parts do
    let (d, eq) := strip part
    let (l,r) ← eq.sides
    let (f, xs) := spine l
    if !clauses.isEmpty && (hd != f || xs.length != arity) then throw s!"inconsistent equations in {n}"
    hd := f
    arity := xs.length
    let ps ← xs.mapM (pattern c d)
    let lhs := if ps.isEmpty then " :=" else "\n  | " ++ ", ".intercalate ps ++ " =>"
    let recurs := isMutual || wf.isSome || (occurrences r).contains (symbol f)
    let (rhs, cases) ← if recurs then body c ctors d r d else do pure (← Render.term c d r, [])
    clauses := clauses ++ lhs ++ " " ++ rhs
    if !cases.isEmpty then
      unless parts.length == 1 && d == arity do throw s!"unsupported case split in {n}"
      splits := cases.eraseDups.map (s!"v{·}")
  let name := symbol hd
  let fn ← target i name
  let binders := String.join (args c.types.length "a" |>.map fun x => " {" ++ x ++ " : Type _}")
  let mut code := s!"noncomputable def {fn}{binders} : {← Render.ty c hd.ty}{clauses}"
  if cfg.incomplete.contains n then
    code := code ++ "\n  | " ++ ", ".intercalate (List.replicate arity "_") ++ " => Classical.choice inferInstance"
  let mut deps := occurrences s.goal
  let mut m := none
  let mut tactic := cfg.decreasing.lookup n
  if let some e := wf then
    let f ← measure e.goal
    let uses := occurrences f
    deps := deps ++ uses
    if tactic.isNone then tactic := uses.findSome? (cfg.measureTactics.lookup ·)
    let vs := args arity
    let rendered ← Render.term c 0 f
    m := some rendered
    code := code ++ s!"\ntermination_by {" ".intercalate vs} => {rendered} ({", ".intercalate vs})"
  else if let some localMeasure := cfg.measures.lookup ((name.drop (cfg.theory.length + 1)).toString) then
    let vs := args arity
    code := code ++ s!"\ntermination_by {" ".intercalate vs} => {localMeasure}"
  if let some t := tactic then code := code ++ "\ndecreasing_by\n  " ++ t
  let proof := if !splits.isEmpty then
      s!"intro {" ".intercalate (args arity "v")}\n  {" <;> ".intercalate (splits.map ("cases " ++ ·))} <;> rw [{fn}] <;> rfl"
    else if wf.isSome || tactic.isSome then
      s!"simp only [All]\n  repeat' apply And.intro\n  all_goals intros; rw [{fn}]"
    else "repeat' first | rfl | apply And.intro | intro"
  return ⟨n, name, code, deps, proof, m, []⟩

/-- HOL4 exports a mutually recursive block as one conjunction. Keep the
    block atomic when sorting dependencies and split its proof by head. -/
private def equations (cfg : Config) (i : Render.Interpretation)
    (ctors : List (String × List String)) (n : String) (s : Seq) (wf : Option Seq) :
    Check Candidate := do
  let parts ← (conjuncts s.goal).mapM fun eq => do
    let (l,_) ← (strip eq).2.sides
    return (symbol (spine l).1, eq)
  let heads := (parts.map Prod.fst).eraseDups
  if heads.length == 1 then
    return ← equationGroup cfg i ctors n s wf (parts.map Prod.snd) false
  if wf.isSome then throw "unsupported joint HOL4 termination relation"
  unless parts.length == heads.length do throw "expected one equation per mutual function"
  let groups ← parts.mapM fun (_,eq) => equationGroup cfg i ctors n s none [eq] true
  let some first := groups.head? | throw "missing equation"
  let indent (x : String) := "  " ++ x.replace "\n" "\n  "
  let code := "mutual\n" ++ "\n".intercalate (groups.map fun g => indent g.code) ++ "\nend"
  let proof := "repeat' apply And.intro\n" ++ "\n".intercalate (groups.map fun g =>
    "  · " ++ g.proof.replace "\n" "\n  ")
  return {first with code, proof, partners := heads.tail}

private def tuple (xs : List String) : String :=
  match xs with
  | [x] => x
  | _ => "⟨" ++ ", ".intercalate xs ++ "⟩"

private def projection (j count : Nat) : String :=
  String.join (List.replicate j ".2") ++ if j+1 == count then "" else ".1"

/-- Transport positive occurrences in a rule premise to an arbitrary closed
    predicate. Unsupported occurrences fail here or in the kernel. -/
private partial def liftPremise (name : String) (t : Term) (h : String) (projectFirst := false) : Check String := do
  if !(occurrences t).contains name then return h
  let (f, xs) := spine t
  if symbol f == name then return if projectFirst then h ++ ".1" else s!"({h} p rules)"
  match symbol f, xs with
  | "HOL4.bool./\\\\", [a,b] =>
    return s!"⟨{← liftPremise name a (h ++ ".1") projectFirst}, {← liftPremise name b (h ++ ".2") projectFirst}⟩"
  | "HOL4.pair.LEX", [a,b,_,_] =>
    return s!"(lex_mono {← mono name a} {← mono name b} _ _ {h})"
  | _, _ => throw s!"unsupported recursive premise for {name}"
where
  mono (n : String) (r : Term) : Check String := do
    if !(occurrences r).contains n then return "(fun _ _ => id)"
    let step := if projectFirst then "(fun _ _ h => h.1)" else "(fun _ _ h => h p rules)"
    if symbol r == n then return step
    if let .app (.declared "HOL4.list.LLEX" ..) s := r then
      if symbol s == n then return s!"(llex_mono {step})"
    throw s!"unsupported relation in LEX for {n}"

private def ruleParts (rule : Term) : Option Term × Term :=
  match rule with
  | .app (.app (.const "HOL4.min.==>" _) a) b => (some a,b)
  | _ => (none, rule)

/-- The least relation closed under the rules is their intersection over
    all closed predicates. This also handles recursion under LEX and LLEX. -/
private def relation (i : Render.Interpretation) (n : String) (s : Seq) : Check Candidate := do
  let parts := conjuncts s.goal
  let mut name := ""
  let mut proof := []
  let mut ty := Ty.bool
  for part in parts, j in [:parts.length] do
    let (d, rule) := strip part
    let (premise, result) := ruleParts rule
    let (f, _) := spine result
    unless j == 0 || name == symbol f do throw "expected a single relation"
    name := symbol f
    ty := f.ty
    let vs := String.join ((args d).map (" " ++ ·))
    let arg ← match premise with
      | none => pure ""
      | some a => do pure (" " ++ (← liftPremise name a "h"))
    let h := if premise.isSome then " h" else ""
    proof := proof ++ [s!"fun{vs}{h} p rules => rules{projection j parts.length}{vs}{arg}"]
  let fn ← target i name
  let constants := i.constants.map fun (k,t,v) => (k,t,if k == name then "p" else v)
  let c := {Render.context s with interp := {i with constants}}
  let vs := " ".intercalate (args (domains ty).length)
  let typ ← Render.ty c ty
  let code := s!"def {fn} : {typ} := fun {vs} => ∀ p : {typ}, {← Render.term c 0 s.goal} → p {vs}"
  return ⟨n, name, code, occurrences s.goal, "exact " ++ tuple proof, none, []⟩

private def specification (cfg : Config) (i : Render.Interpretation) (n : String) (s : Seq) :
    Check Candidate := do
  let name := cfg.theory ++ "." ++ (n.dropEnd 4).toString
  let fn ← target i name
  let some (t, _) := i.constants.lookup name | throw s!"missing scheme of {name}"
  let (d, pred) := strip s.goal
  let vs := " ".intercalate (args d "_b")
  let constants := i.constants.map fun (k,a,v) => (k,a,if k == name then s!"(fun {vs} => z)" else v)
  let c := {Render.context s with interp := {i with constants}}
  let code := s!"noncomputable def {fn} : {← Render.ty c t} := fun {vs} => Classical.epsilon (fun z => {← Render.term c d pred})"
  return ⟨n, name, code, occurrences s.goal, "", none, []⟩

private def sort (pending : List Candidate) : Check (List Candidate) := do
  let mut todo := pending
  let mut result := []
  for _ in [:pending.length] do
    if todo.isEmpty then break
    let (ready, rest) := todo.partition fun x =>
      !todo.any fun y => y.name != x.name && (y.name :: y.partners).any x.deps.contains
    if ready.isEmpty then throw s!"dependency cycle: {todo.map (·.name)}"
    result := result ++ ready
    todo := rest
  return result

/-- Derive the local vocabulary, datatypes, definitions and proof obligations.
    Nothing from the handwritten target vocabulary is used for local names. -/
def generate (cfg : Config) (source : Statements.Export)
    (termination : Option Statements.Export := none) : Check Plan := do
  let pre := cfg.theory ++ "."
  let mut ops := cfg.base.operators
  for d in cfg.datatypes do ops := ops ++ [(pre ++ d, 0, "H_" ++ (← localName d))]
  let mut syms := cfg.base.constants
  for l in source.schemes.splitOn "\n" do
    let k := (l.splitOn "\t").headD ""
    unless k.startsWith pre do continue
    let short := (k.drop pre.length).toString
    let v ← if cfg.internal.contains short then pure "uninterpreted" else
      do pure ("h_" ++ (← localName ((cfg.aliases.lookup short).getD short)))
    syms := syms ++ [(k, v)]
  let initial : Symbols := {cfg.base with operators := ops, constants := syms}
  let table ← initial.table .anonymous
  let all ← source.read table
  let ends ← match termination with | some e => e.read table | none => pure []
  unless (all.map Prod.fst).Nodup && (ends.map Prod.fst).Nodup do throw "duplicate HOL4 fact"
  let mut types := #[]
  let mut datas := []
  let mut bindings := []
  let mut constructors := []
  let mut cases := ("HOL4.list.list_CASE", ["[]", "List.cons"]) :: cfg.importedCases
  for stem in cfg.datatypes do
    let some s := all.lookup (stem ++ "_case_def") | throw s!"missing case equations for {stem}"
    let (d, cs, cmds) ← datatype table.interp s stem
    types := types ++ cmds
    datas := datas ++ [d]
    bindings := bindings ++ cs
    constructors := constructors ++ cs.map (fun (n,_) => (n, stem))
    cases := cases ++ [(pre ++ stem ++ "_CASE", cs.map Prod.snd)]
  let constants := syms.map fun (k,v) => (k, (bindings.lookup k).getD v)
  let symbols := {initial with constants}
  let i := (← symbols.table .anonymous).interp
  let mut defs := []
  for (n,s) in all do
    if n.endsWith "_rules" then
      defs := (← relation i n s) :: defs
    else if cfg.specifications.contains n then
      defs := (← specification cfg i n s) :: defs
    else if n.endsWith "_def" || n.endsWith "_raw" then
      let stem := (n.dropEnd 4).toString
      if n.endsWith "_def" && (all.lookup (stem ++ "_raw")).isSome then continue
      if cfg.internal.contains stem then continue
      let e := ends.lookup (stem ++ "_termination")
      defs := (← (equations cfg i cases n s e).mapError (s!"{n}: " ++ ·)) :: defs
  for (k,v) in constants do
    if k.startsWith pre && v != "uninterpreted" && (bindings.lookup k).isNone then
      unless (defs.filter (fun d => d.name == k || d.partners.contains k)).length == 1 do throw s!"expected exactly one definition of {k}"
  for (n, _) in ends do
    if n.endsWith "_termination" then
      unless defs.any (fun d => d.measure.isSome && d.fact == (n.dropEnd 12).toString ++ "_def") do
        throw s!"unused termination theorem {n}"
  return ⟨symbols, types, datas, constructors, ← sort defs⟩

-- HOL4 right-associates the extra conjuncts in strong induction.
private def strongPremise (name : String) (h : String) : Term → List String
  | .app (.app (.const "HOL4.bool./\\\\" _) l) r =>
      strongPremise name (h ++ ".1") l ++ strongPremise name (h ++ ".2") r
  | t => if symbol (spine t).1 == name then [h ++ ".1", h ++ ".2"] else [h]

private def disjunct (j count : Nat) (s : String) : String :=
  let base := if j+1 == count then s else s!"(Or.inl {s})"
  (List.range j).foldl (fun r _ => s!"(Or.inr {r})") base

/-- Derive ordinary induction by specialization and strong induction by
    specialization to R ∧ P. For inversion, take P to be the right side of
    the cases theorem. Arguments that are variables are parameters of the
    case, the others contribute equality hypotheses. -/
def relationProofs (p : Plan) (src : Statements.Export) : Check (List (String × String)) := do
  let T ← p.symbols.table .anonymous
  let all ← src.read T
  let mut proofs := []
  for d in p.defs.filter (·.fact.endsWith "_rules") do
    let stem ← localName (d.fact.dropEnd 6).toString
    let some rules := all.lookup d.fact | throw "missing rules"
    let some inv := all.lookup (stem ++ "_cases") | throw "missing cases"
    let (arity, eq) := strip inv.goal
    let (_, rhs) ← eq.sides
    let c := {Render.context inv with interp := T.interp}
    let fn ← target T.interp d.name
    let xs := " ".intercalate (args arity "_b")
    let parts := conjuncts rules.goal
    let mut strong := []
    let mut forward := []
    let mut backward := []
    let mut pats := []
    for part in parts, j in [:parts.length] do
      let (count, rule) := strip part
      let (premise, result) := ruleParts rule
      let (_, ys) := spine result
      let vs := args count
      let params := ys.zipIdx.filterMap fun (y,k) => match y with
        | .bound b _ => some (count-1-b, s!"_b{k}")
        | _ => none
      let witnesses := vs.zipIdx.filterMap fun (v,k) => if (params.lookup k).isSome then none else some v
      let actual := vs.zipIdx.map fun (v,k) => (params.lookup k).getD v
      let eqs := List.replicate (arity-params.length) "rfl"
      let step := if premise.isSome then ["h"] else []
      let arg ← match premise with
        | some a => do pure [← liftPremise d.name a "h" true]
        | none => pure []
      let bind := "fun " ++ " ".intercalate (vs ++ step) ++ " => "
      let proj := projection j parts.length
      let base := "base" ++ proj ++ " " ++ " ".intercalate (vs ++ arg)
      let lifted := premise.toList.map fun t => tuple (strongPremise d.name "h" t)
      let next := "step" ++ proj ++ " " ++ " ".intercalate (vs ++ lifted)
      strong := strong ++ [bind ++ tuple [base, next]]
      let introCase := disjunct j parts.length (tuple (witnesses ++ eqs ++ arg))
      forward := forward ++ [bind ++ tuple [base, introCase]]
      pats := pats ++ [tuple (witnesses ++ eqs ++ step)]
      backward := backward ++ ["    · exact base" ++ proj ++ " " ++ " ".intercalate (actual ++ step)]
      for (n,s) in all do
        if n != d.fact && s.goal == part then proofs := (n, s!"exact {stem}_rules{proj}") :: proofs
    -- The export can put strong induction before the rules themselves.
    let base := s!"have base : {← Render.term c 0 rules.goal} := by {d.proof}"
    let inst := s!"fun {xs} => {fn} {xs} ∧ "
    proofs := (stem ++ "_ind", s!"exact fun P h {xs} k => k P h") ::
      (stem ++ "_strongind", s!"intro P step {xs} k
  {base}
  exact (k ({inst}P {xs}) {tuple strong}).2") ::
      (stem ++ "_cases", s!"intro {xs}
  {base}
  apply propext
  constructor
  · intro k
    exact (k ({inst}{← Render.term c arity rhs}) {tuple forward}).2
  · rintro ({" | ".intercalate pats})
{"\n".intercalate backward}") :: proofs
  return proofs

open Lean Elab Command in
def emit (ds : List Candidate) : CommandElabM Unit := do
  for d in ds do
    try elaborateDeclarations #[d.code]
    catch e => throwError "generating {d.fact}: {e.toMessageData}\n{d.code}"
    if (← get).messages.hasErrors then throwError "generating {d.fact} failed\n{d.code}"

end Hol2Lean.Definitions
