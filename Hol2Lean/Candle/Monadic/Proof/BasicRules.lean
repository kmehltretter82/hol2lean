import Hol2Lean.Candle.Monadic.Proof.Discharge
import Hol2Lean.Candle.Monadic.Proof.Trans

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_typeof h_term_CASE h_equation h_proves h_has_type)

theorem orderedSorted : ∀ {l}, Ordered l → Synth.h_hypset_ok l
  | [], _ | [_], _ => trivial
  | _::b::t, h =>
    let k := List.pairwise_cons.mp h
    ⟨k.1 b List.mem_cons_self, orderedSorted (l := b::t) k.2⟩

theorem sequentOk {c t} (h : h_THM c t) : h_sequent_ok_syn t := by
  cases t with
  | Sequent l p =>
    let wf := sequentTyped (j := (theoryOf c,l)) (t := p) h
    exact ⟨orderedSorted (orderedProof (j := (theoryOf c,l)) (p := p) h),
      fun x m => ⟨_,(wf.2.2 x m).bool⟩,_,wf.2.1.bool⟩

private theorem flip {c l a x y}
    (p : h_THM c (.Sequent l (.Comb (.Comb (.Const (lit "=") a) x) y))) :
    h_THM c (.Sequent l (.Comb (.Comb (.Const (lit "=") a) y) x)) := by
  let wf := sequentTyped (j := (theoryOf c,l)) (t := .Comb (.Comb (.Const (lit "=") a) x) y) p
  have ea := eqHead (c := c) (a := a) (x := x) wf.1.2.2 wf.2.1.ok.1
  subst a
  have h : h_proves (theoryOf c,l) (h_equation x y) := p
  rw [sameType (sequentTyped h).2.1]
  exact symmetry h

theorem symCorrect {c t} (p : h_THM c t) : Correct c (h_SYM t) := by
  have fail : Correct c (h_raise_Failure (lit "SYM")) := failedWith _
  cases t with
  | Sequent l t =>
    cases t <;> try exact fail
    case Comb f y =>
      cases f <;> try exact fail
      case Comb h x =>
        cases h <;> try exact fail
        case Const n a =>
          rw [Monadic.Facts.SYM_def]
          simp only [h_term_CASE, nameCase, letIn, matchName]
          apply guardOk
          intro name
          change n = lit "=" at name
          subst n
          exact returned (flip p)

theorem symRun (l x y) (e : h_typeof x = h_typeof y) :
    h_SYM (.Sequent l (h_equation x y)) = stExReturn (.Sequent l (h_equation y x)) := by
  change cond ((61 : UInt8) = 61)
    (stExReturn (H_thm.Sequent l (.Comb (.Comb (equals (h_typeof x)) y) x)) : Op)
    (h_raise_Failure (lit "SYM")) = _
  rw [cond, ite_eq_left rfl, e]
  rfl

theorem assumeRun {c x s} (hx : h_TERM c x) (hs : h_STATE c s) :
    h_ASSUME x s = cond (h_typeof x = h_bool_ty)
      (stExReturn (.Sequent [x] x)) (h_raise_Failure (lit "ASSUME: not a proposition")) s := by
  rw [Monadic.Facts.ASSUME_def, bindSuccess (op := h_type_of x) (typeOfOk c s x ⟨hx,hs⟩),
    typeEq, (termTypeOk c x ⟨hs.2.1,hx⟩).1]
  rfl

theorem assumeCorrect {c x s r s'} (hx : h_TERM c x) (hs : h_STATE c s)
    (run : h_ASSUME x s = (r,s')) : s' = s ∧ ∀ t, r = .success t → h_THM c t :=
  let step : h_typeof x = h_bool_ty → h_THM c (.Sequent [x] x) := fun e =>
    Synth.Syntax.proves_ASSUME x (theoryOf c)
      ⟨contextTheoryOk hs.2.1,
      Eq.mp (congrArg (Synth.h_has_type x) e) (typing (standardSig hs.2.1) x hx).1,hx⟩
  guardOk (msg := lit "ASSUME: not a proposition") (fun e => returned (step e))
    s r s' ((assumeRun hx hs).symm.trans run)

theorem hypCorrect {ε : Type u} [Nonempty ε] {c t v s s'} {r : Exc H_thm ε}
    (p : h_THM c t) (q : h_THM c v) (_hs : h_STATE c s)
    (run : h_PROVE_HYP t v s = (r,s')) : s' = s ∧ ∀ th, r = .success th → h_THM c th := by
  cases t with
  | Sequent l x =>
    cases v with
    | Sequent k y =>
      have step := discharge (thy := theoryOf c) (l := l) (r := k) (p := x) (q := y) p q
      rw [← unionEq, ← removeEq] at step
      exact ⟨(congrArg Prod.snd run).symm,fun _ h =>
        let e := Exc.success.inj ((congrArg Prod.fst run).trans h)
        e ▸ (show h_THM c (.Sequent (h_term_union k (h_term_remove y l)) x) from step)⟩

end Hol2Lean.Candle.Monadic.Proof
