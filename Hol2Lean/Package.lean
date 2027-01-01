import Hol2Lean.Generate

namespace Hol2Lean

/-- Transport a sequent proof across a permutation of its hypotheses. -/
theorem Seq.transport {s t : Seq} (h : s.same t) {M : Model} (p : M.Valid s) : M.Valid t :=
  let same := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  fun w H => (congrArg (M.TrueAt w) (eq_of_beq same.1)).mp
    (p w fun x hx => H x (List.contains_iff_mem.mp (List.all_eq_true.mp same.2 x hx)))

/-- A module interface contains actual proofs, with their remaining obligations. -/
structure Binding where
  name : String
  fact : Fact
  classical : Bool := false
  deriving Inhabited

structure Library where
  definitions : List Definition := []
  exports : List Binding := []
  packages : List String := []

def Library.standard : Library :=
  {exports := [⟨"Imports.eta", givenFact 0 Reference.eta, false⟩,
               ⟨"Imports.selection", givenFact 0 Reference.selection, true⟩]}

def Library.lookup (lib : Library) (s : Seq) : Check Binding := do
  let some e := lib.exports.find? (fun b => b.fact.seq.same s)
    | throw s!"unresolved external sequent{← Render.signature s}"
  return e

private structure Discharge (ss : List Seq) where
  needs : List Seq
  supply : ∀ M, Inputs M needs → Inputs M ss

private def Library.discharge (lib : Library) : (ss : List Seq) → Check (Discharge ss)
  | [] => return ⟨[], fun _ _ _ h => nomatch h⟩
  | s :: ss => do
    let b ← lib.lookup s
    if h : b.fact.seq.same s then
      let tail ← lib.discharge ss
      return ⟨(b.fact.imports ++ tail.needs).eraseDups, fun M i t ht =>
        (List.mem_cons.mp ht).elim
          (fun e => e.symm ▸ Seq.transport h (b.fact.valid M fun q hq =>
            i q (List.mem_eraseDups.mpr (List.mem_append_left _ hq))))
          (fun mem => tail.supply M (fun q hq =>
            i q (List.mem_eraseDups.mpr (List.mem_append_right _ hq))) t mem)⟩
    throw "invalid import link"

def Library.link (lib : Library) (p : Fact) : Check Fact := do
  let d ← lib.discharge p.imports
  return ⟨p.line,p.seq,d.needs,fun M i => p.valid M (d.supply M i)⟩

def Term.usesSelect : Term → Bool
  | .const "select" _ => true
  | .lam _ b | .defined _ _ b => b.usesSelect
  | .app f x => f.usesSelect || x.usesSelect
  | _ => false

def Seq.usesSelect (s : Seq) := (s.goal :: s.hyps).any Term.usesSelect

structure Package where
  label : String
  index : Nat
  machine : Machine
  links : List (Nat × String)
  outputs : Array Binding
  declarations : Array String
  classical : Std.HashSet Nat

def Package.stem (i : Nat) := s!"p{i}n"
def Package.outputName (i line : Nat) := s!"p{i}e{line}"

/-- Each article has its own stack, dictionary and line numbers. Only previous
    definitions and checked exports cross the boundary. Never interpolate a
    package or article name into Lean source. -/
def Library.compile (lib : Library) (label input : String) : Check (Library × Package) := do
  if lib.packages.contains label then throw s!"duplicate package {label}"
  let decoded ← (readBytes input.toUTF8 lib.definitions).mapError (s!"{label}: " ++ ·)
  let m := decoded.machine
  let i := lib.packages.length
  let stem := Package.stem i
  let mut source := #[]
  let mut classical : Std.HashSet Nat := {}
  let mut links := []
  let mut exports := #[]
  for n in m.nodes do
    let atLine := s!"{label} line {n.line} ({n.command}): "
    if let .defineConst d := n.rule then
      source := source.push (← Render.definition d)
    if let .defineConstList ds _ := n.rule then
      for (_,d) in ds do source := source.push (← Render.definition d)
    if let .external s := n.rule then
      let b ← (lib.lookup s).mapError (atLine ++ ·)
      links := (n.line,b.name) :: links
      if b.classical then classical := classical.insert n.line
    if n.seq.usesSelect || n.rule.parents.any (fun p => classical.contains p.line) then
      classical := classical.insert n.line
    let resolve := fun s => do
      let b ← lib.lookup s
      Render.invoke (Render.context s) b.name b.fact.seq
    source := source.push (← (Render.node n stem resolve).mapError (atLine ++ ·))
  for e in m.exports do
    let name := Package.outputName i e.line
    let fact ← lib.link e.proof
    source := source.push (← Render.output name fact stem)
    exports := exports.push (Binding.mk name fact (classical.contains fact.line))
  let next := {definitions := m.definitions, exports := exports.toList ++ lib.exports,
               packages := label :: lib.packages : Library}
  return (next, ⟨label, i, m, links.reverse, exports, source, classical⟩)

def Package.elaborate (p : Package) : Lean.Elab.Command.CommandElabM Unit :=
  elaborateDeclarations p.declarations

end Hol2Lean
