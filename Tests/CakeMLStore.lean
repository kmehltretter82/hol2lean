import Hol2Lean.CakeML.WeakS
import Tests.CakeMLStoreDirect

namespace Hol2Lean.CakeML.Store.Tests
open Candle Candle.Faithful

variable {α : Type u} {β : Type v} [Nonempty α] [Nonempty β]

-- Review the public signatures independently of the article renderer.
example (s : FMap α β) : storeTypeExtension s s := store_type_extension_refl α β s

example (s t u : FMap α β) :
    storeTypeExtension s t ∧ storeTypeExtension t u → storeTypeExtension s u :=
  store_type_extension_trans α β s t u

example : ∀ old new : FMap α β, storeTypeExtension old new → weakS new old :=
  store_type_extension_weakS α β

example : Meaning.Holds Table.table store_type_extension_weakS.source :=
  store_type_extension_weakS.holds

-- Control for the scope of reuse. The first article alone lacks the
-- weakening vocabulary supplied by the library before the freeze.
run_cmd do
  let minimal := {symbols with schemes := initial.schemes}
  let T ← IO.ofExcept (minimal.table `Hol2Lean.CakeML.Store.Minimal)
  discard <| IO.ofExcept (initial.read T)
  match heldOut.read T with
  | .ok _ => throwError "expected weakS to require the weakening library"
  | .error msg =>
    unless msg.endsWith "unknown constant HOL4.weakening.weakS" do
      throwError "unexpected failure reading storeWeakS: {msg}"

-- Adding a fresh key really is asymmetric. Reversing weakS would fail here.
private def one := fupdate (fempty : FMap Nat Bool) (0, true)
private noncomputable def grown := funion one fempty

private theorem grows : storeTypeExtension fempty grown :=
  ⟨one, rfl, fun k => .inr (flookup_empty k)⟩

example : weakS grown fempty := store_type_extension_weakS Nat Bool _ _ grows

example : ¬weakS fempty grown := by
  intro h
  have inserted : flookup grown 0 = some true := by
    simp [grown, one, lookupUnion, flookup_update, optionCase]
  simpa [flookup_empty] using h 0 true inserted

-- Union itself permits shadowing. Store extension must exclude that case.
private noncomputable def replaced := funion (fupdate fempty (0, false)) one

example : ¬storeTypeExtension one replaced := by
  intro h
  have keep := store_type_extension_weakS Nat Bool _ _ h 0 true
  simp [replaced, one, lookupUnion, flookup_update, optionCase] at keep

run_cmd do
  for n in [``store_type_extension_refl.holds, ``store_type_extension_trans.holds,
      ``store_type_extension_weakS.holds, ``direct] do
    discard <| Statements.checkedAxioms n

end Hol2Lean.CakeML.Store.Tests
