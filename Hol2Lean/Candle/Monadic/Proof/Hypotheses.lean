import Hol2Lean.Candle.Monadic.Proof.Compare

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_ORDAV h_ORDA h_TERM_UNION)

def Diagonal (e : Env) := every (uncurry fun x y => h_term_eq x y) e

theorem Diagonal.head {x y e} (h : Diagonal ((x,y)::e)) : x = y :=
  (termEq x y).mp (h _ List.mem_cons_self)

theorem Diagonal.tail {x y e} (h : Diagonal ((x,y)::e)) : Diagonal e :=
  fun p m => h p (.tail _ m)

theorem Diagonal.push {e} (h : Diagonal e) (x) : Diagonal ((x,x)::e) :=
  fun p m => (List.mem_cons.mp m).elim (fun k => k.symm ▸ (termEq x x).mpr rfl) (h p)

theorem emptyDiag : Diagonal [] := fun _ h => nomatch h

private theorem varSelf (s) : ∀ {e}, Diagonal e → h_ORDAV e s s = .eq
  | [], _ => by rw [h_ORDAV, termSelf]
  | (x,y)::_, h => by
    rw [h_ORDAV, h.head]
    by_cases k : s = y <;> simp [cond, k, varSelf s h.tail]

private theorem ordaSelf : ∀ t {e}, Diagonal e → h_ORDA e t t = .eq
  | .Var .., _, d => by rw [h_ORDA]; exact varSelf _ d
  | .Const .., _, _ => by rw [h_ORDA]; exact termSelf _
  | .Comb f x, _, d => by
    rw [h_ORDA]
    simp [letIn, ordaSelf f d, ordaSelf x d, cond]
  | .Abs v t, _, d => by
    rw [h_ORDA]
    simp [letIn, typeSelf, ordaSelf t (d.push v), cond]

private theorem ordavEq : ∀ e s t, h_ordav e s t = h_ORDAV e s t
  | [], s, t => by rw [h_ordav, h_ORDAV, cmpTerm]
  | (_,_)::e, s, t => by rw [h_ordav, h_ORDAV]; simp only [termEq, ordavEq e s t]

private theorem skipSame (e s t k) (h : k = h_ORDA e s t) :
    cond (s = t ∧ Diagonal e) Ordering.eq k = h_ORDA e s t := by
  by_cases d : s = t ∧ Diagonal e
  · rw [cond, ite_eq_left d, d.1, ordaSelf _ d.2]
  · rw [cond, ite_eq_right d, h]

theorem ordaEq (e s t) : h_orda e s t = h_ORDA e s t := by
  induction s generalizing e t <;> rw [Monadic.Facts.orda_def] <;> apply skipSame <;>
    rw [Synth.Syntax.ORDA_def] <;> cases t <;>
    simp_all [pairCase, Synth.h_term_CASE, ordavEq, cmpTerm, cmpType]

theorem unionEq : ∀ l r, h_term_union l r = h_TERM_UNION l r
  | [], _ | _::_, [] => by rw [h_term_union, h_TERM_UNION]
  | x::l, y::r => by
    rw [h_term_union, h_TERM_UNION]
    simp only [letIn, ordaEq, unionEq l r, unionEq l (y::r), unionEq (x::l) r]
termination_by l r => l.length + r.length

end Hol2Lean.Candle.Monadic.Proof
