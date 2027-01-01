import Hol2Lean.Parmove.Inputs

/- Measure how many of the 220 article inputs the tactic proves. The import
   was stopped here, so this is a record of its state, not a replay. -/
namespace Hol2Lean.Parmove.Inputs
open Lean Elab Command
open scoped Hol2Lean.Replay
set_option maxHeartbeats 20000000
set_option linter.all false
set_option Elab.async false
run_cmd do
  let i ← ofExcept interpretation
  let src ← IO.FS.readFile "experiments/parmove/required.art"
  let m ← ofExcept (readArticle ("6\nversion\n" ++ src) [] i.vocabulary)
  let mut failed := #[]
  for n in m.nodes, k in [1:m.nodes.size+1] do
    let sig ← ofExcept (Render.signature n.seq i)
    let saved ← get
    let ok ← try
        elaborateDeclarations #[s!"theorem input{k}{sig} := by hol_input"]
        let name := Name.str `Hol2Lean.Parmove.Inputs s!"input{k}"
        let deps ← if (← getEnv).contains name then liftCoreM (collectAxioms name) else pure #[``sorryAx]
        pure !((← get).messages.hasErrors || deps.contains ``sorryAx)
      catch _ => pure false
    unless ok do failed := failed.push k
    set saved
  unless m.nodes.size == 220 && failed.size == 59 do
    throwError "{m.nodes.size} inputs, {failed.size} left: {failed}"
