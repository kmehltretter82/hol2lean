import Hol2Lean.Parmove.Library

/- HOL4's stored facts about the parmove definitions, proved for the Lean
   definitions. The statements are read from HOL4's export. -/
namespace Hol2Lean.Parmove.Inputs.Faithful
open Classical
open scoped Hol2Lean.Replay

theorem splitAt_eq {α β} (P : Nat → α → Prop) (k : List α → List α → β) (l : List α) :
    splitAt P k l = splitAtPki (fun i x => decide (P i x)) k l := by
  induction l generalizing P k with
  | nil => rfl
  | cons h t ih => simp only [splitAt, splitAtPki, decide_eq_true_eq, ih]

theorem last_eq {α} [Nonempty α] : ∀ (l : List α) (h : l ≠ []), last l = l.getLast h
  | [_], _ => rfl
  | _ :: b :: t, _ => by rw [last, List.getLast_cons_cons]; exact last_eq (b :: t) _

private def stepInd := "intro P h a b s
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  cases s
  · exact h₁ _ _ _ _ _
  · exact h₂ _ _ _ _ _
  · exact h₃ _ _ _ _ _ _ _
  · exact h₄ _ _ _ _ _
  · rename_i h; exact h₅ _ _ _ _ _ _ _ h
  · rename_i h; exact h₆ _ _ _ _ h"

private def dstepInd := "intro P h a b s
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  cases s
  · exact h₁ _ _ _
  · rename_i h; exact h₂ _ _ _ _ h
  · rename_i h; exact h₃ _ _ _ _ _ _ _ h
  · rename_i h; exact h₄ _ _ _ _ _ _ h
  · rename_i h; exact h₅ _ _ _ _ _ _ _ h
  · rename_i h; exact h₆ _ _ _ _ h"

def proofs : List (String × String) := [
  ("windmill_def", "exact fun _ => rfl"),
  ("wf_def", "exact fun _ _ _ => rfl"),
  ("eqenv_def", "exact fun _ _ => rfl"),
  ("parsem_def", "exact fun _ _ => rfl"),
  ("sem_def", "exact fun _ _ _ _ => rfl"),
  ("parmove_def", "exact fun _ => rfl"),
  ("seqsem_def", "exact ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("path_def", "simp [All, path]
  exact fun _ _ _ _ _ => eq_comm"),
  ("step_rules", "exact ⟨fun _ _ _ _ _ => .self, fun _ _ _ _ _ => .start, fun _ _ _ _ _ _ _ => .extend,
    fun _ _ _ _ _ => .save, fun _ _ _ _ _ _ _ h => .emit h, fun _ _ _ _ h => .finish h⟩"),
  ("step_ind", stepInd), ("step_strongind", stepInd),
  ("step_cases", "intro a b
  refine propext ⟨fun s => ?_, ?_⟩
  · cases s
    · exact .inl ⟨_, _, _, _, _, rfl, rfl⟩
    · exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl⟩)))
    · rename_i h; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩))))
    · rename_i h; exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl, h⟩))))
  · rintro (⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩ | ⟨_, _, _, _, rfl, rfl, h⟩)
    · exact .self
    · exact .start
    · exact .extend
    · exact .save
    · exact .emit h
    · exact .finish h"),
  ("dstep_rules", "exact ⟨fun _ _ _ => .self, fun _ _ _ _ h => .start h, fun _ _ _ _ _ _ _ h => .extend h,
    fun _ _ _ _ _ _ h => .save h, fun _ _ _ _ _ _ _ h => .emit h, fun _ _ _ _ h => .finish h⟩"),
  ("dstep_ind", dstepInd), ("dstep_strongind", dstepInd),
  ("dstep_cases", "intro a b
  refine propext ⟨fun s => ?_, ?_⟩
  · cases s
    · exact .inl ⟨_, _, _, rfl, rfl⟩
    · rename_i h; exact .inr (.inl ⟨_, _, _, _, rfl, rfl, h⟩)
    · rename_i h; exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩))
    · rename_i h; exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, rfl, h⟩)))
    · rename_i h; exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩))))
    · rename_i h; exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, rfl, h⟩))))
  · rintro (⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, h⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩ |
      ⟨_, _, _, _, _, _, rfl, rfl, h⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, h⟩ | ⟨_, _, _, _, rfl, rfl, h⟩)
    · exact .self
    · exact .start h
    · exact .extend h
    · exact .save h
    · exact .emit h
    · exact .finish h"),
  ("seqsem_ind", "intro P h l ρ
  induction l generalizing ρ with
  | nil => exact h.1 ρ
  | cons m l ih => exact h.2 m.1 m.2 l ρ (ih _)"),
  ("path_ind", "intro P h l
  induction l with
  | nil => exact h.1
  | cons a t ih =>
    cases t with
    | nil => exact h.2.1 a
    | cons b t => exact h.2.2 a.1 a.2 b.1 b.2 t ih"),
  ("pmov_ind", "intro P h st
  induction st using Parmove.pmov.induct with
  | case1 l =>
    refine h _ ⟨fun _ _ _ _ _ _ e => ?_, fun _ _ _ _ e => ?_⟩
    · obtain ⟨e, rfl, rfl, rfl⟩ := e; cases e
    · obtain ⟨e, rfl⟩ := e; cases e
  | case2 m t b l ih | case3 m b l ih =>
    exact h _ ⟨fun _ _ _ _ _ _ _ => ih, fun _ _ _ _ _ => ih⟩"),
  ("pmov_def", "rintro ⟨_ | ⟨m, t⟩, _ | ⟨n, b⟩, l⟩ <;>
    simp [pmov, fstep, pairCase, listCase, Parmove.pmov]"),
  ("fstep_def", "rintro ⟨_ | ⟨⟨d, s⟩, t⟩, _ | ⟨⟨d', s'⟩, b⟩, l⟩
  · rfl
  · simp only [fstep, Parmove.fstep, pairCase, listCase, splitAt_eq, splitAtPki]
    by_cases hb : b = []
    · simp [extend, null, cond, hb]
    · simp [extend, null, cond, hb, letIn, uncurry, snoc, last_eq]
  · simp [fstep, Parmove.fstep, pairCase, listCase, cond]
  · simp only [fstep, Parmove.fstep, pairCase, listCase, splitAt_eq]
    congr 1
    · funext _ _; congr
    · funext t₁ rt₂
      cases rt₂ with
      | cons _ _ => rfl
      | nil =>
        by_cases hb : b = []
        · simp [extend, null, cond, hb]
        · simp [extend, null, cond, hb, letIn, uncurry, snoc, last_eq]")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Library.table.table `Hol2Lean.Parmove.Inputs.Library.Table)
  Statements.proveAll Library.definitions T proofs (skip := ["path_def_primitive", "pmov_def_primitive"])

end Hol2Lean.Parmove.Inputs.Faithful
