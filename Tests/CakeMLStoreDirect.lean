import Hol2Lean.CakeML.Store

/- Direct comparison on the same definitions, without importing the
   translated weakS theorem. Use the same proof to isolate certification. -/
namespace Hol2Lean.CakeML.Store.Tests
open Candle Candle.Faithful

theorem direct (α : Type u) [Nonempty α] (β : Type v) [Nonempty β] :
    ∀ old new : FMap α β, storeTypeExtension old new → weakS new old := by
  rintro old new ⟨extra, rfl, fresh⟩ k v hv
  simpa only [lookupUnion, (fresh k).resolve_right (by simp [hv]), optionCase] using hv

end Hol2Lean.CakeML.Store.Tests
