import Hol2Lean.Candle.Faithful.Syntax

/- HOL4's facts about the library constants in holSyntax, each certified
   and proved for its Lean meaning. -/
namespace Hol2Lean.Candle.Faithful
open Classical Standard

theorem flookup_empty (a : α) : flookup (fempty : FMap α β) a = none := by
  unfold flookup
  exact dite_eq_right fun ⟨_, h⟩ => h

theorem flookup_update (m : FMap α β) (k a : α) (b : β) :
    flookup (fupdate m (k, b)) a = if k = a then some b else flookup m a := by
  apply Option.ext
  intro c
  rw [flookup_eq]
  by_cases h : k = a
  · subst h
    simp [fupdate, eq_comm]
  · simp [fupdate, h, Ne.symm h, flookup_eq]

/-- Tactics by HOL4 theory and name. -/
def proofs : List (String × String) := Lib.proofs ++ [
  ("finite_map_FLOOKUP_EMPTY", "exact flookup_empty _"),
  ("finite_map_FLOOKUP_UPDATE", "exact flookup_update _ _ _ _"),
  ("finite_map_FLOOKUP_EXT", "exact propext ⟨congrArg flookup, fmap_ext⟩"),
  ("finite_map_fmap_INDUCT", "exact fun _ h => fmap_induct h.1 h.2"),
  ("finite_map_FDOM_FEMPTY", "funext a
  exact propext ⟨fun ⟨_, h⟩ => h, False.elim⟩"),
  ("finite_map_FDOM_FUPDATE", "intro m k b
  funext a
  by_cases h : a = k <;> simp [fdom, fupdate, insert, h]"),
  ("finite_map_FRANGE_FLOOKUP", "exact propext (exists_congr fun _ => (flookup_eq _ _ _).symm)"),
  ("alist_alist_to_fmap_thm", "exact ⟨rfl, rfl⟩"),
  ("mlstring_explode_implode", "exact fun _ => rfl"),
  ("mlstring_implode_explode", "exact fun _ => rfl"),
  ("mlstring_mlstring_lt_inv_image", "rfl"),
  ("mlstring_mlstring_size_def", "exact fun _ => rfl"),
  ("holSyntaxLib_result_11", "simp [All]"),
  ("holSyntaxLib_result_distinct", "simp [All]"),
  ("holSyntaxLib_result_induction", "intro P h x
  cases x
  · exact h.1 _
  · exact h.2 _"),
  ("holSyntaxLib_RESULT_def", "exact fun _ => rfl"),
  ("holSyntaxLib_CLASH_def", "exact fun _ => rfl"),
  ("holSyntaxLib_IS_RESULT_def", "exact ⟨fun _ => rfl, fun _ => rfl⟩"),
  ("holSyntaxLib_IS_CLASH_def", "exact ⟨fun _ => rfl, fun _ => rfl⟩"),
  ("holSyntaxLib_REV_ASSOCD_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("holSyntaxLib_ALPHAVARS_def", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("holSyntaxLib_LIST_INSERT_def", "intro x l
  by_cases h : x ∈ l <;> simp [listInsert, cond, holds, listSet, h]"),
  ("holSyntaxLib_LIST_UNION_def", "exact fun _ _ => rfl"),
  ("holSyntaxLib_INORDER_INSERT_def", "exact fun _ _ => rfl"),
  ("holSyntaxLib_STRING_SORT_def", "exact fun _ => rfl")]

namespace Table
set_option linter.all false in
run_cmd do
  Statements.defineTable Faithful.table
end Table

/-- Facts that fix the constants without a defining equation. -/
def constructors : List (String × String) := Lib.constructors ++ [
  ("HOL4.finite_map.FEMPTY", "finite_map_FLOOKUP_EMPTY"), ("HOL4.finite_map.FUPDATE", "finite_map_FLOOKUP_UPDATE"),
  ("HOL4.finite_map.FLOOKUP", "finite_map_FLOOKUP_EXT"), ("HOL4.finite_map.FRANGE", "finite_map_FRANGE_FLOOKUP")]

namespace Library
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Statements.proveAll library T proofs
end Library

end Hol2Lean.Candle.Faithful
