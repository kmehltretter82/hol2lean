import Hol2Lean.Certify
import Hol2Lean.Generated

namespace Hol2Lean

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let (_,ps) ← Lean.ofExcept (Library.load standardArticles)
  for p in ps do
    for b in p.outputs do
      Lean.Elab.Command.liftCoreM (Bridge.certify (.str `Hol2Lean.Replay b.name) b.fact.seq)
  let input := include_str "../experiments/list-export/hol4/listPilot.art"
  let m := (← Lean.ofExcept (readBytes input.toUTF8)).machine
  let r ← Lean.ofExcept (replay m)
  for (name,target) in Reference.targets do
    let some root := r.api.lookup name | throwError "missing replay root"
    let some e := m.exports.find? (·.proof.seq.same target) | throwError "missing export"
    Lean.Elab.Command.liftCoreM (Bridge.certify (.str `Hol2Lean.Replay root) e.proof.seq)

end Hol2Lean
