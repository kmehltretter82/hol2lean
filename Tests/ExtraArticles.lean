import Hol2Lean.Data

namespace Hol2Lean

def booleanArticles := [
  ("axiom-choice", include_str "../.replay/opentheory/data/theories/axiom-choice/axiom-choice.art"),
  ("bool-int", include_str "../.replay/opentheory/data/theories/bool-int/bool-int.art"),
  ("bool-ext", include_str "../.replay/opentheory/data/theories/bool-ext/bool-ext.art"),
  ("bool-class", include_str "../.replay/opentheory/data/theories/bool-class/bool-class.art")]

def functionArticles := [
  ("function-def", include_str "../.replay/opentheory/data/theories/function-def/function-def.art"),
  ("function-thm", include_str "../.replay/opentheory/data/theories/function-thm/function-thm.art")]

def dataArticles := [
  ("natural-thm", include_str "../.replay/opentheory/data/theories/natural-thm/natural-thm.art"),
  ("list-append-def", include_str "../.replay/opentheory/data/theories/list-append-def/list-append-def.art"),
  ("natural-add-def", include_str "../.replay/opentheory/data/theories/natural-add-def/natural-add-def.art")]

def buildArticles (previous articles : List (String × String)) (data := false) :
    Lean.Elab.Command.CommandElabM Unit := do
  let (basic,_) ← Lean.ofExcept (Library.load standardArticles)
  let base ← if data then Lean.ofExcept basic.withData else pure basic
  let (start,_) ← Lean.ofExcept (Library.load previous base)
  let mut lib := start
  for (label,src) in articles do
    let before ← IO.monoMsNow
    let (next,p) ← Lean.ofExcept (lib.compile label src)
    p.elaborate
    lib := next
    Lean.logInfo m!"{label} checked {p.machine.nodes.size} steps, {p.outputs.size} exports in {(← IO.monoMsNow) - before} ms"

end Hol2Lean
