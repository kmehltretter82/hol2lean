import Hol2Lean.Candle.Monadic.Library

namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN add_eq listSize_mem)
export Lib (cond optionCase)

def config : Check Definitions.Config := do
  let types := ["thm","hol_refs","hol_exn"]
  let mutualDecrease := "all_goals subst_vars
  all_goals simp only [h_type_size, listSize, add_eq, id, bit1] <;> omega"
  return {
    theory := "HOL4.holKernel"
    base := ← base
    datatypes := types
    internal := types.flatMap fun t => ["_ABS","_CONS","_REP"].map (t ++ ·)
    importedCases := [
      ("HOL4.holSyntax.type_CASE", ["H_type.Tyvar","H_type.Tyapp"]),
      ("HOL4.holSyntax.term_CASE", ["H_term.Var","H_term.Const","H_term.Comb","H_term.Abs"])]
    measures := [
      ("type_eq","h_type_size x0"), ("type_list_eq","listSize h_type_size x0"),
      ("type_cmp","h_type_size x0"), ("type_list_cmp","listSize h_type_size x0"),
      ("type_subst","h_type_size x1"), ("qmap_type_subst","listSize h_type_size x1"),
      ("tyvars","h_type_size x0"), ("term_union","x0.length + x1.length"),
      ("variant","remaining x0 x1"), ("inst_aux","h_my_term_size x2")]
    decreasing := [
      ("type_eq_def", mutualDecrease), ("type_cmp_def", mutualDecrease),
      ("type_subst_def", mutualDecrease),
      ("tyvars_def", "all_goals subst_vars
  all_goals simp only [h_type_size, add_eq]
  have := listSize_mem (f := h_type_size) ‹_ ∈ _›
  omega"),
      ("term_union_def", "all_goals subst_vars; simp only [List.length_cons] <;> omega"),
      ("variant_def", "all_goals subst_vars; exact fewer _ _ _ _ (by assumption)"),
      ("inst_aux_def", "all_goals subst_vars
  all_goals simp only [h_my_term_size, retrySize, add_eq, id, bit1] <;> omega")] }

def plan : Check Definitions.Plan := do Definitions.generate (← config) kernel

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  elaborateDeclarations p.types
  Definitions.emit (p.defs.takeWhile (·.fact != "variant_def"))

end Hol2Lean.Candle.Monadic
