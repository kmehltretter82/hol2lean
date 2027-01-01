import Hol2Lean.Candle.Monadic.Induction

namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN)
export Lib (cond optionCase)

/-- Replacing every field makes the result independent of the starting record,
    in particular of the unspecified value used in HOL4 record literals. -/
theorem literal (a b c d e r) :
    h_the_type_constants_fupd (const a) (h_the_term_constants_fupd (const b)
      (h_the_axioms_fupd (const c) (h_the_context_fupd (const d) (h_oracle_fupd (const e) r)))) =
      H_hol_refs.hol_refs a b c d e := by
  cases r <;> rfl

private def recordMap := "simp only [All]\n  repeat' apply And.intro
  all_goals intro r; cases r; intros; rfl"

private def recordComp := "repeat' apply And.intro
  all_goals first
    | (intro f g; funext r; cases r; rfl)
    | (intro k f g; funext x; simp only [compose]; cases k x; rfl)"

def recordProofs : List (String × String) := [
  ("hol_refs_updates_eq_literal","simp [All, literal]"),
  ("hol_refs_literal_nchotomy","intro r\n  cases r <;> simp [literal]"),
  ("hol_refs_literal_11","simp [All, literal]"),
  ("hol_refs_fupdselfid",recordMap), ("hol_refs_accfupds",recordMap),
  ("hol_refs_fupdfupds",recordMap), ("hol_refs_fupdcanon",recordMap),
  ("hol_refs_fupdfupds_comp",recordComp), ("hol_refs_fupdcanon_comp",recordComp),
  ("hol_refs_fn_updates","clauses"), ("hol_refs_accessors","clauses"),
  ("hol_refs_component_equality","intro x y\n  cases x <;> cases y <;>
    simp [h_the_type_constants, h_the_term_constants, h_the_axioms, h_the_context, h_oracle]"),
  ("FORALL_hol_refs","intro P
  simp only [All, literal]
  exact propext ⟨fun h a b c d e => h _, fun h r => by cases r; apply h⟩"),
  ("EXISTS_hol_refs","intro P
  simp only [literal]
  exact propext ⟨fun ⟨.hol_refs a b c d e,h⟩ => ⟨a,b,c,d,e,h⟩, fun ⟨a,b,c,d,e,h⟩ => ⟨_,h⟩⟩")]

theorem termMem (x : H_term) (l : List H_term) : h_term_mem x l = (x ∈ l) := by
  induction l <;> simp_all [h_term_mem, termEq]

theorem nameMem (x : MLString) (l : List MLString) : h_mlstring_mem x l = (x ∈ l) := by
  induction l <;> simp_all [h_mlstring_mem]

theorem termInsert : h_term_list_insert = listInsert := by
  funext x l
  by_cases h : x ∈ l <;> simp [h_term_list_insert, cond, termMem, listInsert, h]

theorem nameInsert : h_mlstring_list_insert = listInsert := by
  funext x l
  by_cases h : x ∈ l <;> simp [h_mlstring_list_insert, cond, nameMem, listInsert, h]

def extraProofs : List (String × String) := [
  ("type_eq_thm","exact ⟨typeEq, typeListEq⟩"), ("term_eq_thm","exact termEq"),
  ("vfree_in_thm","exact freeInEq"), ("term_mem_thm","exact termMem _v0"),
  ("mlstring_mem_thm","exact nameMem _v0"),
  ("term_list_insert_thm","exact termInsert"), ("mlstring_list_insert_thm","exact nameInsert"),
  ("term_list_union_thm","rw [h_term_list_union, termInsert]\n  rfl"),
  ("mlstring_list_union_thm","funext l k\n  rw [h_mlstring_list_union, nameInsert]\n  rfl"),
  ("term_list_subtract_thm","funext l k\n  simp only [h_term_list_subtract, subtractList, termMem]")]

end Hol2Lean.Candle.Monadic
