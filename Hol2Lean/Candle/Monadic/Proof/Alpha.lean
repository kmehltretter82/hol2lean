import Hol2Lean.Candle.Monadic.Proof.Hypotheses

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_typeof h_term_ok h_RACONV h_ACONV)

private theorem pairSelf (s) : ∀ {e}, Diagonal e → alphaPair e (s,s)
  | [], _ => rfl
  | (_,y)::_, d => by
    rw [alphaPair, d.head]
    by_cases h : s = y
    · exact .inl (by rw [h])
    · exact .inr ⟨Ne.symm h,Ne.symm h,pairSelf s d.tail⟩

theorem alphaComb {e f g x y} (hf : h_RACONV e (f,g)) (hx : h_RACONV e (x,y)) :
    h_RACONV e (.Comb f x,.Comb g y) :=
  Synth.Syntax.RACONV_rules.2.2.1 e f g x y ⟨hf,hx⟩

private theorem alphaSelf : ∀ t {e}, Diagonal e → h_RACONV e (t,t)
  | .Var n a, e, d => Synth.Syntax.RACONV_rules.1 e a a n n (pairSelf _ d)
  | .Const n a, e, _ => Synth.Syntax.RACONV_rules.2.1 e a n
  | .Comb f x, _, d => alphaComb (alphaSelf f d) (alphaSelf x d)
  | .Abs v b, e, d => Synth.Syntax.RACONV_rules.2.2.2 e b b v v ⟨rfl,alphaSelf b (d.push v)⟩

theorem alphaRefl (t) : h_ACONV t t := alphaSelf t emptyDiag

private theorem alphaVarsEq : ∀ e s t, h_alphavars e s t = alphaPair e (s,t)
  | [], s, t => by rw [h_alphavars, termEq, alphaPair]
  | (x,y)::e, s, t => by
    rw [h_alphavars, alphaPair, termEq, termEq, alphaVarsEq e s t]
    by_cases h : s = x <;> by_cases k : t = y <;> simp [cond, h, k, Ne.symm]

private theorem shortcut (e s t k) (h : k = h_RACONV e (s,t)) :
    cond (s = t ∧ Diagonal e) True k = h_RACONV e (s,t) := by
  by_cases d : s = t ∧ Diagonal e
  · rw [cond, ite_eq_left d, d.1]
    exact (eq_true (alphaSelf _ d.2)).symm
  · rw [cond, ite_eq_right d, h]

private theorem alphaEq {sig : Sig} : ∀ s t e, h_term_ok sig s → h_term_ok sig t →
    h_raconv e s t = h_RACONV e (s,t) := by
  intro s
  induction s <;> intro t e hs ht <;>
    rw [Monadic.Facts.raconv_def] <;> apply shortcut <;> rw [Synth.Syntax.RACONV_cases] <;>
    cases t <;> simp [pairCase, Synth.h_term_CASE, termEq, alphaVarsEq, and_assoc, and_left_comm, and_comm]
  case Const.Const => simp only [eq_comm]
  case Comb.Comb f x hf hx g y => rw [hf g e hs.1 ht.1, hx y e hs.2.1 ht.2.1]
  case Abs.Abs v b _ ih w d =>
    obtain ⟨_,_,rfl,_,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 sig v b).mp hs
    obtain ⟨_,_,rfl,_,hd⟩ := (Synth.Syntax.term_ok_def.2.2.2 sig w d).mp ht
    simp [ih d _ hb hd, typeEq, h_typeof]

theorem aconvEq {c x y} (hx : h_TERM c x) (hy : h_TERM c y) : h_aconv x y = h_ACONV x y :=
  alphaEq x y [] hx hy

theorem theoremTerms (c l p) (h : h_THM c (.Sequent l p)) :
    every (h_TERM c) l ∧ h_TERM c p :=
  let wf := sequentTyped (j := (theoryOf c,l)) (t := p) h
  ⟨fun _ m => (wf.2.2 _ m).ok,wf.2.1.ok⟩

theorem termParts (c n a v x y) :
    (h_TERM c (.Var n a) → h_TYPE c a) ∧
    (h_TERM c (.Const n a) → h_TYPE c a) ∧
    (h_TERM c (.Abs (.Var v a) x) → h_TERM c x ∧ h_TYPE c a) ∧
    (h_TERM c (.Comb x y) → h_TERM c x ∧ h_TERM c y) :=
  ⟨id, fun h => ((Synth.Syntax.term_ok_def.2.1 (sigOf c) n a).mp h).elim fun _ k => k.2.1,
   fun h => ((Synth.Syntax.term_ok_def.2.2.2 (sigOf c) _ x).mp h).elim fun _ k =>
     k.elim fun _ e => ⟨e.2.2, (H_term.Var.inj e.1).2.symm ▸ e.2.1⟩,
   fun h => ⟨h.1,h.2.1⟩⟩

end Hol2Lean.Candle.Monadic.Proof
