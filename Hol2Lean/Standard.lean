import Hol2Lean.Package

namespace Hol2Lean

def standardArticles := [
  ("bool-def", include_str "../experiments/opentheory/bool-def.art"),
  ("axiom-extensionality", include_str "../experiments/opentheory/axiom-extensionality.art")]

def Library.load (articles : List (String × String)) (start := Library.standard) :
    Check (Library × Array Package) := do
  let mut lib := start
  let mut packages := #[]
  for (label,src) in articles do
    let (next,p) ← lib.compile label src
    packages := packages.push p
    lib := next
  return (lib,packages)

namespace Replay

set_option maxHeartbeats 0 in
run_cmd do
  let (_,packages) ← Lean.ofExcept (Library.load standardArticles)
  for p in packages do p.elaborate

end Replay

-- The raw T is equality of identity functions. Eliminate the replayed
-- definition of universal quantification to expose the ordinary Lean binder.
theorem Imports.i3 (α : Type u) [Nonempty α] (β : Type v) [Nonempty β] :
    ∀ t : α → β, (fun x => t x) = t :=
  fun t => Eq.mpr (congrFun (Replay.p1e361 α β) t) (show Replay.d0 from rfl)

end Hol2Lean
