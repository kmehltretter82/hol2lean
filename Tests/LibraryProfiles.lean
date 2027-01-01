import Hol2Lean.Audit
import Hol2Lean.Certify
import Tests.Addition

open Lean Hol2Lean

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let (lib,_) ← ofExcept (Library.load standardArticles)
  let basis ← ofExcept lib.withData
  let mut base := basis
  let mut profiles := #[]
  for (label,src) in booleanArticles ++ functionArticles ++ dataArticles do
    let (next,p) ← ofExcept (base.compile label src)
    for b in p.outputs do
      let n := Name.str `Hol2Lean.Replay b.name
      Elab.Command.liftCoreM (Bridge.certify n b.fact.seq)
      discard <| Elab.Command.liftCoreM (Audit.axioms (n ++ `correspondence) b.fact.seq.usesSelect)
    profiles := profiles.push (← Elab.Command.liftCoreM (Audit.package p basis))
    base := next
  for name in [``Hol2Lean.Imports.natInduction, ``Hol2Lean.Imports.succInjective,
               ``Hol2Lean.Imports.succNonzero, ``Hol2Lean.Imports.listRecursion] do
    discard <| Elab.Command.liftCoreM (Audit.axioms name)
  for name in [``Hol2Lean.Replay.append_agrees, ``Hol2Lean.Replay.add_agrees] do
    logInfo m!"{name} uses {← Elab.Command.liftCoreM (Audit.axioms name true)}"
  IO.FS.writeFile ".replay/library.json" (Json.arr profiles).compress
