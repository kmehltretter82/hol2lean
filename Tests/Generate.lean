import Hol2Lean.Generate

open Hol2Lean

#eval show IO Unit from do
  let m := (← IO.ofExcept (readBytes (← IO.FS.readBinFile "experiments/list-export/hol4/listPilot.art"))).machine
  let r ← IO.ofExcept (replay m)
  let source := "import Hol2Lean.Standard\n\nnamespace Hol2Lean.Replay\n\n" ++
    String.intercalate "\n" r.declarations.toList ++ "\nend Hol2Lean.Replay\n"
  IO.FS.writeFile ".replay/inventory.json" r.inventory.compress
  IO.FS.writeFile ".replay/Generated.lean" source
  IO.println r.api
