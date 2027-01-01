import Tests.ExtraArticles

open Hol2Lean

-- Measure the first actual reader failure in the next packages. An unresolved
-- package never contributes any theorems to the checked count.
#eval show IO Unit from do
  let (std,_) ← IO.ofExcept (Library.load standardArticles)
  let (base,_) ← IO.ofExcept (Library.load (booleanArticles ++ functionArticles ++ dataArticles)
    (← IO.ofExcept std.withData))
  for n in ["axiom-infinity","natural-def","list-def","list-append-thm","natural-add-thm"] do
    let path := s!".replay/opentheory/data/theories/{n}/{n}.art"
    let input ← IO.FS.readFile path
    let before ← IO.monoMsNow
    match base.compile n input with
    | .error msg => IO.println s!"{n} {(← IO.monoMsNow) - before}ms {msg}"
    | .ok _ => throw (IO.userError s!"{n} reached replay, move it into the checked set")
