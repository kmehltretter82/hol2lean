import Hol2Lean.Generate

/- A very deep, narrow proof. It measures the cost of the proof graph and
   repeated declaration checking with fixed-size terms and no external imports. -/
namespace Hol2Lean.Scale

def chain (n : Nat) : Check Machine := do
  let base := include_str "refl.art"
  let input := base.replace "refl\n" ("refl\n" ++ String.join (List.replicate n "sym\n"))
  let m ← readArticle input
  unless m.nodes.size == n+1 && m.exports.size == 1 && m.stack.isEmpty do
    throw "unexpected stress graph"
  return m

set_option maxHeartbeats 0 in
run_cmd do
  let m ← Lean.ofExcept (chain 10000)
  for n in m.closure m.exports[0]!.proof do
    let cmd ← Lean.ofExcept (Lean.Parser.runParserCategory (← Lean.getEnv) `command
      (← Lean.ofExcept (Render.node n)))
    Lean.Elab.Command.elabCommand cmd
  Lean.logInfo m!"checked {m.nodes.size} nodes, {m.tokens} tokens"

example (p : Prop) : p = p := n10016 p
#print axioms n10016

end Hol2Lean.Scale
