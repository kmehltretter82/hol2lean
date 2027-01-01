import Hol2Lean.Replay

open Hol2Lean

#eval show IO Unit from do
  let m ← IO.ofExcept (readArticle (← IO.FS.readFile "experiments/list-export/hol4/listPilot.art"))
  let r ← IO.ofExcept (replay m)
  let source := "import Hol2Lean.Imports\nimport Hol2Lean.Semantics\n\nnamespace Hol2Lean.Replay\n\n" ++
    String.intercalate "\n" r.declarations.toList ++ "\nend Hol2Lean.Replay\n"
  IO.FS.writeFile ".replay/inventory.json" r.inventory.compress
  IO.FS.writeFile ".replay/Generated.lean" source
  IO.println r.api
