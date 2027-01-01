import Hol2Lean.Candle.Monadic.Recursion

/- When instantiation retries after a clash, vsubst_aux has replaced a
   variable with another variable. Such a substitution preserves the size
   used in the termination proof, including under nested abstractions. -/
namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN add_eq)
export Lib (cond optionCase)

theorem variantSize (l t) : h_my_term_size (h_variant l t) = h_my_term_size t := by
  induction l, t using h_variant.induct <;> rw [h_variant.eq_def] <;> simp_all [cond, h_my_term_size]

def Small (l : List (H_term × H_term)) := ∀ p ∈ l, h_my_term_size p.1 = 1

theorem Small.cons {l} (h : Small l) (x y) (hx : h_my_term_size x = 1) : Small ((x,y)::l) :=
  fun p m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ hx) (h p)

theorem Small.filter {l} (h : Small l) (p) : Small (Lib.filter p l) :=
  fun _ m => h _ (List.mem_filter.mp m).1

theorem Small.lookup (x a) : ∀ {l}, Small l →
    h_my_term_size (h_rev_assocd_term (.Var x a) l (.Var x a)) = 1
  | [], _ => rfl
  | p :: l, h => by
    simp only [h_rev_assocd_term, pairCase, cond]
    split
    · exact h p List.mem_cons_self
    · exact Small.lookup x a (l := l) (fun q m => h q (.tail _ m))

theorem sizeVar {v} (h : ¬¬h_is_var v) : h_my_term_size v = 1 := by
  cases v <;> simp_all [h_is_var, h_term_CASE, h_my_term_size, bit1]

theorem substSize (t) : ∀ {l}, Small l → h_my_term_size (h_vsubst_aux l t) = h_my_term_size t := by
  induction t with
  | Var x a => exact fun h => h.lookup x a
  | Const => exact fun _ => rfl
  | Comb x y ih jh =>
    intro l h
    simp only [h_vsubst_aux, letIn, cond]
    split <;> simp [h_my_term_size, ih h, jh h]
  | Abs v b _ ih =>
    intro l h
    simp only [h_vsubst_aux, letIn, cond]
    repeat' split
    all_goals try rfl
    · rw [h_my_term_size, variantSize, ih ((h.filter _).cons _ v ((variantSize _ _).trans (sizeVar ‹_›))), h_my_term_size]
    · rw [h_my_term_size, ih (h.filter _), h_my_term_size]

theorem retrySize (n a y t) :
    h_my_term_size (h_vsubst_aux [(.Var n a, y)] t) = h_my_term_size t :=
  substSize t ((show Small [] from fun _ h => nomatch h).cons _ _ rfl)

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  Definitions.emit (p.defs.dropWhile (·.fact != "inst_aux_def"))

end Hol2Lean.Candle.Monadic
