import Hol2Lean.Render
import Lean.Data.Json
import Std.Data.HashSet.Basic

namespace Hol2Lean

open Lean (Json toJson)

def Machine.closure (m : Machine) (p : Fact) : Array Node := Id.run do
  let mut seen : Std.HashSet Nat := {p.line}
  let mut used := #[]
  for n in m.nodes.reverse do
    if seen.contains n.line then
      used := used.push n
      for a in n.rule.parents do seen := seen.insert a.line
  return used.reverse

def Machine.treeSizes (m : Machine) : Std.HashMap Nat Nat := Id.run do
  let mut counts : Std.HashMap Nat Nat := {}
  for n in m.nodes do
    let size := n.rule.parents.foldl (fun k a => k + counts.getD a.line 0) 1
    counts := counts.insert n.line size
  return counts

def Machine.resolve (m : Machine) : Check (List (Nat × Nat)) := do
  let mut refs := []
  for n in m.nodes do
    if let .external s := n.rule then
      let i ← (Reference.resolve s).mapError (s!"line {n.line} (axiom): " ++ ·)
      refs := (n.line,i) :: refs
  return refs.reverse

structure Replay where
  declarations : Array String
  api : List (String × String)
  inventory : Json
  blocked : List String


private def internalName (name : String) : String :=
  match name with
  | "APPEND_NIL" => "appendNil"
  | "APPEND_ASSOC" => "appendAssoc"
  | _ => "reverseAppend"

def replay (m : Machine) (withhold : Option Nat := none) : Check Replay := do
  let imports ← m.resolve
  let expected := Reference.targets
  unless m.exports.size == expected.length do throw "expected exactly three exports"
  let mut emitted : Std.HashSet Nat := {}
  let mut source : Array String := #[]
  let mut results := #[]
  let mut api := []
  let mut blocked := []
  let sizes := m.treeSizes
  for (name,target) in expected do
    let some e := m.exports.find? (fun out => out.proof.seq.same target)
      | throw s!"missing expected sequent for {name}"
    let used := m.closure e.proof
    let deps := (used.toList.filterMap fun n => imports.lookup n.line).mergeSort
    if withhold.any deps.contains then
      blocked := name :: blocked
      continue
    let start := emitted.size
    for n in used do
      if emitted.contains n.line then continue
      source := source.push (← (Render.node n).mapError (s!"line {n.line} ({n.command}): " ++ ·))
      emitted := emitted.insert n.line
    let internal := internalName name
    source := source.push (← Render.output internal e.proof)
    api := (name,internal) :: api
    results := results.push (Json.mkObj [
      ("name", toJson name), ("thm", toJson e.line), ("proof", toJson e.proof.line),
      ("signature", toJson (← Render.signature e.proof.seq)), ("imports", toJson deps),
      ("distinct", toJson used.size), ("new", toJson (emitted.size-start)),
      ("tree", toJson (sizes.getD e.proof.line 0))])
  let mut external := #[]
  let mut edges := #[]
  for n in m.nodes do
    if let some i := imports.lookup n.line then
      external := external.push (Json.mkObj [("id", toJson i), ("line", toJson n.line),
        ("signature", toJson (← Render.signature n.seq))])
    edges := edges.push (.arr #[toJson n.line, toJson n.command, toJson (n.rule.parents.map Fact.line)])
  let inventory := Json.mkObj [
    ("tokens", toJson m.tokens), ("stack", toJson m.stack.length),
    ("maxDepth", toJson m.depth), ("dictionary", toJson m.dict.size),
    ("imports", .arr external), ("exports", .arr results), ("edges", .arr edges)]
  return ⟨source, api.reverse,
          inventory,blocked.reverse⟩

end Hol2Lean
