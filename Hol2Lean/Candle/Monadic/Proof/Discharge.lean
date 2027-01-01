import Hol2Lean.Candle.Monadic.Proof.Merge

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_proves h_equation h_ACONV h_TERM_UNION h_TERM_REMOVE h_ORDA)

/-- Derive a version of any closed proof with a single additional
    assumption. On a tie use the exact representative a, even if its
    binders differ from p. -/
private theorem singleton {thy : Thy} {a p}
    (proof : h_proves (thy,[]) p) (ok : Valid thy.1 a) : h_proves (thy,[a]) p := by
  let wf := sequentTyped proof
  let assumed := Synth.Syntax.proves_ASSUME a thy ⟨wf.1,ok.bool,ok.ok⟩
  by_cases same : cmp p a = .eq
  · have reflP := Synth.Syntax.proves_REFL p thy ⟨wf.1,wf.2.1.ok⟩
    have mp := Synth.Syntax.proves_EQ_MP [] [a] p a p thy ⟨reflP,assumed,(cmpEq p a).mp same⟩
    rwa [leftNil] at mp
  · have keep : h_TERM_REMOVE p [a] = [a] := by
      simp [h_TERM_REMOVE, letIn, cond, show h_ORDA [] p a ≠ .eq from same]
    have eq := Synth.Syntax.proves_DEDUCT_ANTISYM a p [a] [] thy ⟨assumed,proof⟩
    rw [keep, h_TERM_REMOVE, rightNil] at eq
    have mp := Synth.Syntax.proves_EQ_MP [a] [a] a a p thy ⟨eq,assumed,alphaRefl a⟩
    rwa [mergeCovered _ _ (orderedProof assumed) (orderedProof assumed) (.refl _)] at mp

private theorem liftClosed {thy : Thy} {p} (base : h_proves (thy,[]) p) :
    ∀ l, Ordered l → every (Valid thy.1) l → h_proves (thy,l) p
  | [], _, _ => base
  | a::l, ord, ok => by
    let pair := List.pairwise_cons.mp ord
    have tail := liftClosed base l pair.2 fun x h => ok x (.tail _ h)
    let wf := sequentTyped base
    have reflP := Synth.Syntax.proves_REFL p thy ⟨wf.1,wf.2.1.ok⟩
    have one := singleton reflP (ok a List.mem_cons_self)
    have mp := Synth.Syntax.proves_EQ_MP [a] l p p p thy ⟨one,tail,alphaRefl p⟩
    have merge : h_TERM_UNION [a] l = a::l := by
      cases l with
      | nil => exact rightNil _
      | cons b r => rw [mergeLT [] r (pair.1 b List.mem_cons_self), leftNil]
    rwa [merge] at mp

theorem weaken {thy : Thy} {l r p} (h : h_proves (thy,l) p)
    (ord : Ordered r) (ok : every (Valid thy.1) r) (incl : Covered l r) :
    h_proves (thy,r) p := by
  let wf := sequentTyped h
  have reflP := Synth.Syntax.proves_REFL p thy ⟨wf.1,wf.2.1.ok⟩
  have all := liftClosed reflP r ord ok
  have mp := Synth.Syntax.proves_EQ_MP r l p p p thy ⟨all,h,alphaRefl p⟩
  rwa [mergeCovered _ _ ord (orderedProof h) incl] at mp

/-- DEDUCT_ANTISYM and EQ_MP first establish the desired conclusion.
    Weakening then restores the exact representatives of the kernel merge. -/
theorem discharge {thy : Thy} {l r p q}
    (hp : h_proves (thy,l) p) (hq : h_proves (thy,r) q) :
    h_proves (thy,h_TERM_UNION r (h_TERM_REMOVE q l)) p :=
  let a := h_TERM_REMOVE p r
  let b := h_TERM_REMOVE q l
  let eq := Synth.Syntax.proves_DEDUCT_ANTISYM q p r l thy ⟨hq,hp⟩
  let mp := Synth.Syntax.proves_EQ_MP (h_TERM_UNION a b) r q q p thy ⟨eq,hq,alphaRefl q⟩
  let sl := orderedProof hp
  let sr := orderedProof hq
  let sb := removeOrdered q sl
  let m := merged r b sr sb
  let sub := merged a b (removeOrdered p sr) sb
  let both := merged _ r sub.ordered sr
  weaken mp m.ordered
    (fun t ht => (m.source t ht).elim ((sequentTyped hq).2.2 t)
      fun k => (sequentTyped hp).2.2 t ((removal q l).subset k))
    fun t ht => (both.source t ht).elim
      (fun h => (sub.source t h).elim
        (fun k => m.left t ((removal p r).subset k)) (m.right t)) (m.left t)

end Hol2Lean.Candle.Monadic.Proof
