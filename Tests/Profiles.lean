import Hol2Lean.Audit
import Hol2Lean

open Lean Hol2Lean

set_option maxHeartbeats 0 in
run_cmd do
  let (_,packages) ← ofExcept (Library.load standardArticles)
  for p in packages do
    for b in p.outputs do
      let n := Name.str `Hol2Lean.Replay b.name ++ `correspondence
      discard <| Elab.Command.liftCoreM (Audit.axioms n b.fact.seq.usesSelect)
  let profiles ← packages.mapM fun p => Elab.Command.liftCoreM (Audit.package p)
  IO.FS.writeFile ".replay/packages.json" (Json.arr profiles).compress
  let m := (← ofExcept (readBytes (← IO.FS.readBinFile "experiments/list-export/hol4/listPilot.art"))).machine
  let rows ← m.nodes.mapM fun n =>
    Elab.Command.liftCoreM (Audit.profile s!"n{n.line}" false [("line",toJson n.line)])
  IO.FS.writeFile ".replay/list-axioms.json" (Json.arr rows).compress
