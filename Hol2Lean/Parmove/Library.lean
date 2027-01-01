import Hol2Lean.Parmove.Inputs
import Hol2Lean.Statements

/- The symbol table for parmove, and HOL4's facts about the library constants
   in it, proved for their Lean meanings. -/
namespace Hol2Lean.Parmove.Inputs.Library
open Classical
open scoped Hol2Lean.Replay

def library : Statements.Export where
  article := include_str "../../experiments/statements/parmoveLibrary.art"
  names := include_str "../../experiments/statements/parmoveLibrary.names"
  schemes := include_str "../../experiments/statements/parmoveLibrary.tsv"

def definitions : Statements.Export where
  article := include_str "../../experiments/statements/parmoveDefs.art"
  names := include_str "../../experiments/statements/parmoveDefs.names"
  schemes := include_str "../../experiments/statements/parmoveDefs.tsv"

def correctness : Statements.Export where
  article := include_str "../../experiments/statements/parmoveReplay.art"
  names := include_str "../../experiments/statements/parmoveReplay.names"
  schemes := include_str "../../experiments/statements/parmoveReplay.tsv"

/-- `WF` and `WFREC` only occur in HOL4's internal encodings of recursion. -/
def meanings : List (String × String) :=
  symbols ++ [("HOL4.relation.WF", "uninterpreted"), ("HOL4.relation.WFREC", "uninterpreted")]

def table := Statements.symbols [library, definitions, correctness] operators meanings

/-- Facts that fix the constants without a defining equation. -/
def constructors : List (String × String) := [
  ("HOL4.min.@", "bool_SELECT_AX"), ("HOL4.num.0", "num_NOT_SUC"), ("HOL4.num.SUC", "num_INV_SUC"),
  ("HOL4.list.NIL", "list_NOT_NIL_CONS"), ("HOL4.list.CONS", "list_list_11"),
  ("HOL4.option.NONE", "option_NOT_NONE_SOME"), ("HOL4.option.SOME", "option_SOME_11"),
  ("HOL4.pair.,", "pair_CLOSED_PAIR_EQ")]

def proofs : List (String × String) := [
  ("bool_T_DEF", "simp"),
  ("bool_F_DEF", "exact propext ⟨False.elim, fun h => h False⟩"),
  ("bool_FORALL_DEF", "funext P
  exact propext ⟨fun h => funext fun x => eq_true (h x), fun h x => of_eq_true (congrFun h x)⟩"),
  ("bool_EXISTS_DEF", "funext P
  exact propext ⟨fun h => Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩"),
  ("bool_AND_DEF", "funext a b
  exact propext ⟨fun h _ k => k h.1 h.2, fun h => h _ And.intro⟩"),
  ("bool_OR_DEF", "funext a b
  exact propext ⟨fun h _ f g => h.elim f g, fun h => h _ Or.inl Or.inr⟩"),
  ("bool_NOT_DEF", "rfl"),
  ("bool_COND_DEF", "funext t a b
  have h : ∃ x, (t = True → x = a) ∧ (t = False → x = b) :=
    ⟨cond t a b, by by_cases h : t <;> simp [cond, h]⟩
  have k := Classical.epsilon_spec h
  by_cases ht : t
  · exact (by simp [cond, ht] : cond t a b = a).trans (k.1 (eq_true ht)).symm
  · exact (by simp [cond, ht] : cond t a b = b).trans (k.2 (eq_false ht)).symm"),
  ("bool_IN_DEF", "rfl"),
  ("bool_LET_DEF", "rfl"),
  ("bool_BOOL_CASES_AX", "exact fun t => Classical.propComplete t"),
  ("bool_ETA_AX", "exact fun _ => rfl"),
  ("bool_SELECT_AX", "exact fun _ x h => Classical.epsilon_spec ⟨x, h⟩"),
  ("combin_UPDATE_def", "exact fun _ _ => rfl"),
  ("combin_o_DEF", "exact fun _ _ => rfl"),
  ("combin_I_THM", "exact fun _ => rfl"),
  ("num_NOT_SUC", "exact fun _ => nofun"),
  ("num_INV_SUC", "exact fun _ _ => Nat.succ.inj"),
  ("num_INDUCTION", "exact fun _ h n => Nat.rec h.1 h.2 n"),
  ("pair_FST", "exact fun _ _ => rfl"),
  ("pair_SND", "exact fun _ _ => rfl"),
  ("pair_PAIR", "exact fun _ => rfl"),
  ("pair_CLOSED_PAIR_EQ", "exact fun _ _ _ _ => Prod.mk.injEq _ _ _ _"),
  ("pair_UNCURRY", "exact fun _ _ => rfl"),
  ("pair_pair_CASE_def", "exact fun _ _ => rfl"),
  ("option_NOT_NONE_SOME", "exact fun _ => nofun"),
  ("option_SOME_11", "exact fun _ _ => Option.some.injEq _ _"),
  ("option_option_induction", "exact fun _ h x => Option.rec h.1 h.2 x"),
  ("option_IS_SOME_DEF", "simp [All, isSome]"),
  ("list_NOT_NIL_CONS", "exact fun _ _ => nofun"),
  ("list_list_11", "exact fun _ _ _ _ => List.cons.injEq _ _ _ _"),
  ("list_list_INDUCT", "exact fun _ h l => List.rec h.1 (fun a t ih => h.2 t ih a) l"),
  ("list_list_case_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("list_APPEND", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_MAP", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_EVERY_DEF", "simp [All, every]"),
  ("list_NULL_DEF", "simp [All, null]"),
  ("list_REVERSE_DEF", "exact ⟨rfl, fun _ _ => List.reverse_cons⟩"),
  ("list_SNOC", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_FRONT_DEF", "refine ⟨rfl, fun h t => ?_⟩
  cases t <;> simp [cond]"),
  ("list_LAST_DEF", "intro h t
  cases t <;> simp [cond, last]"),
  ("list_LIST_TO_SET_DEF", "simp [All, listSet]"),
  ("list_ALL_DISTINCT", "simp [All, holds, listSet]"),
  ("list_ZIP_def", "exact ⟨fun _ => rfl, fun l => by cases l <;> rfl, fun _ _ _ _ => rfl⟩"),
  ("list_splitAtPki_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("misc_UPDATE_LIST_THM", "exact fun _ => ⟨rfl, fun _ _ => rfl⟩")]

namespace Table
set_option linter.all false in
run_cmd do
  Statements.defineTable Library.table
end Table

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Library.table.table `Hol2Lean.Parmove.Inputs.Library.Table)
  ofExcept (Statements.checkDefined T [library, definitions] constructors ["=", "HOL4.min.==>"])
  Statements.proveAll library T proofs

end Hol2Lean.Parmove.Inputs.Library
