import Hol2Lean.Package

namespace Hol2Lean.Audit
open Lean

/-- This records the dependencies of the actual Lean declaration, including
    its type. Missing declarations and forbidden axioms fail the audit. -/
def axioms (n : Name) (allowChoice := false) : CoreM (Array Name) := do
  let _ ← getConstInfo n
  let deps ← collectAxioms n
  for a in deps do
    unless a == ``propext || a == ``Quot.sound || (allowChoice && a == ``Classical.choice) do
      throwError "disallowed axiom {a} in {n}"
  return deps

def profile (id : String) (allowChoice : Bool) (fields : List (String × Json)) : CoreM Json := do
  let n := Name.str `Hol2Lean.Replay id
  let deps ← axioms n allowChoice
  return Json.mkObj ([
    ("declaration", toJson n.toString), ("axioms", toJson (deps.map Name.toString)),
    ("choice", toJson (deps.contains ``Classical.choice)), ("axiomFree", toJson deps.isEmpty)
  ] ++ fields)

def package (p : Package) (basis := Library.standard) : CoreM Json := do
  let m := p.machine
  let mut nodes := #[]
  for n in m.nodes do
    let link := p.links.lookup n.line
    let id := Package.stem p.index ++ toString n.line
    if let some origin := link then
      let info ← getConstInfo (Name.str `Hol2Lean.Replay id)
      let expected := if origin.startsWith "Imports." then
        Name.str `Hol2Lean.Imports (origin.drop 8).toString
      else Name.str `Hol2Lean.Replay origin
      unless info.getUsedConstantsAsSet.contains expected do
        throwError "missing dependency {expected} in {id}"
    nodes := nodes.push (← profile id (p.classical.contains n.line) [
      ("line",toJson n.line), ("rule",toJson n.command),
      ("parents",toJson (n.rule.parents.map Fact.line)), ("import",toJson link),
      ("mentionsSelect",toJson n.seq.usesSelect)])
  let mut exports := #[]
  let mut seen : Std.HashSet Nat := {}
  for e in m.exports, b in p.outputs do
    let used := m.closure e.proof
    let before := seen.size
    for n in used do seen := seen.insert n.line
    let mut needs : Array String := #[]
    for s in b.fact.imports do
      if s.same Reference.eta then needs := needs.push "extensionality"
      else if s.same Reference.selection then needs := needs.push "choice"
      else if let some origin := basis.exports.find? (fun b => b.fact.line == 0 && b.fact.seq.same s) then
        needs := needs.push origin.name
      else throwError "unexpected primitive obligation in {b.name}"
    exports := exports.push (← profile b.name b.classical [
      ("line",toJson e.line), ("proof",toJson b.fact.line), ("needs",toJson needs),
      ("signature", toJson (← ofExcept (Render.signature b.fact.seq))),
      ("distinct",toJson used.size), ("new",toJson (seen.size-before)),
      ("imports",toJson (used.filterMap fun n => p.links.lookup n.line)),
      ("mentionsSelect",toJson b.fact.seq.usesSelect)])
  return Json.mkObj [("package",toJson p.label), ("tokens",toJson m.tokens),
    ("nodes",.arr nodes), ("exports",.arr exports), ("used",toJson seen.size)]

end Hol2Lean.Audit
