import Hol2Lean.Candle.Monadic.Model

namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN add_eq)
export Lib (cond optionCase)

mutual
  theorem typeEq (x y : H_type) : h_type_eq x y = (x = y) := by
    cases x <;> cases y <;> simp [h_type_eq, cond]
    case Tyapp.Tyapp _ a _ b => simp [typeListEq a b] <;> grind
  termination_by h_type_size x
  decreasing_by simp only [h_type_size, add_eq, id, bit1]; omega

  theorem typeListEq (l k : List H_type) : h_type_list_eq l k = (l = k) := by
    cases l <;> cases k <;> simp [h_type_list_eq, cond]
    case cons.cons x xs y ys => simp [typeEq x y, typeListEq xs ys] <;> grind
  termination_by listSize h_type_size l
  decreasing_by all_goals simp only [listSize] <;> omega
end

theorem termEq (x y : H_term) : h_term_eq x y = (x = y) := by
  induction x generalizing y <;> cases y <;> simp_all [h_term_eq, cond, typeEq] <;> grind

theorem freeInEq (n a) (t : H_term) : h_VFREE_IN (.Var n a) t = h_vfree_in (.Var n a) t := by
  induction t <;> simp_all [h_VFREE_IN, h_vfree_in, termEq, eq_comm]

noncomputable def remaining (avoid : List H_term) (v : H_term) : Nat :=
  sizeOf (avoid.flatMap Synth.freeNames) - (match v with | .Var n _ => sizeOf n.bytes | _ => 0)

private theorem append_one (xs : List UInt8) (x) : sizeOf xs < sizeOf (xs ++ [x]) := by
  induction xs <;> simp_all [List.cons.sizeOf_spec] <;> omega

theorem fewer (l : List H_term) (s : MLString) (a : H_type) (b : UInt8)
    (h : existsIn (h_vfree_in (.Var s a)) l) :
    remaining l (.Var (strcat s (.implode [b])) a) < remaining l (.Var s a) := by
  obtain ⟨t,mem,hit⟩ := h
  have bound := List.sizeOf_lt_of_mem (List.mem_flatMap.mpr
    (show ∃ u ∈ l, s.bytes ∈ Synth.freeNames u from
      ⟨t, mem, Synth.freeName_mem ((freeInEq s a t).mpr hit)⟩))
  exact Nat.sub_lt_sub_left bound (append_one s.bytes b)

attribute [local wf_preprocess] Lib.cond

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  Definitions.emit ((p.defs.dropWhile (·.fact != "variant_def")).takeWhile (·.fact != "inst_aux_def"))

end Hol2Lean.Candle.Monadic
