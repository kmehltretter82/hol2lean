import Hol2Lean.CakeML.Source

namespace Hol2Lean.CakeML.Source.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def proofs : List (String × String) := [
  ("store_assign_type_sound", "exact fun _ _ _ _ _ _ h => assignSound h.1 h.2.1 h.2.2"),
  ("store_alloc_type_sound", "exact fun _ _ _ _ _ h => allocSound (typeVStable model) h.2.1 h.2.2"),
  ("weakCT_def", compute), ("weakCT_refl", "exact fun _ _ _ => id"),
  ("weakCT_trans", "exact fun h k v e => h.1 k v (h.2 k v e)"),
  ("weakCT2", "intro a b k v h
  simp [lookupUnion,h,optionCase]"),
  ("weakS_refl", "exact fun _ _ _ => id"),
  ("weakS_bind", "exact fun l t m fresh => store_type_extension_weakS _ _ _ _ (freshUpdate fresh t)"),
  ("type_sv_weakening", "exact fun _ _ _ _ _ _ h => weakenCell (typeVStable model) h.1 h.2.1 h.2.2"),
  ("type_s_weakening", "exact fun _ _ _ _ h => weakenStore (typeVStable model) h.1 h.2"),
  ("ctMap_ok_def", compute), ("type_sv_def", compute),
  ("type_s_def", "simp [All, typeStore, Imp]"),
  ("type_s_reference", "exact fun h => reference h.1 h.2"),
  ("constructor_type_stamp_index", "exact fun h => h.1.2.2.2 _ _ _ _ _ _ _ ⟨h.2.2,h.2.1⟩")] ++ Datatype.proofs ⟨"store_t", "CellType", "cellTypeCase", 3⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Source.checkedTable
  for x in [storeSound, storeWeakening, storeInvariants] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Source.Facts
