import Hol2Lean.Replay

open Hol2Lean

-- Invoked by scripts/check.py --coverage after fetching the pinned packages.
#eval show IO Unit from do
  for (name,expected) in [
      ("bool-def", "line 118 (defineConst): unknown command"),
      ("axiom-extensionality", "line 81 (constTerm): expected interpreted constant with matching type, got Data.Bool.!")] do
    let path := s!".replay/opentheory/data/theories/{name}/{name}.art"
    let raw ← IO.FS.readFile path
    match readArticle raw with
    | .error msg =>
      unless msg.contains expected do throw (IO.userError msg)
      IO.println s!"{name}: {msg}"
    | .ok m =>
      throw (IO.userError s!"{name} now decodes {m.exports.size} exports, update the coverage test")
