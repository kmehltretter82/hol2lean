import Hol2Lean.Candle.Semantics.Soundness
import Hol2Lean.Candle.Monadic.Proof.Contracts

/- The ten rules as HOL4 states them in holSoundnessScript.sml. Valid premises
   give a valid conclusion, whether or not the premises can be derived. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Monadic (h_bool_ty)
open Synth (H_type H_term h_term_ok h_has_type h_type_ok h_theory_ok h_equation h_ACONV h_VFREE_IN h_VSUBST
  h_TERM_UNION h_TERM_REMOVE h_TERM_IMAGE)

variable {U : Type u} [Nonempty U] {mem : U → U → Prop} {thy : Thy} {l r : List H_term}

theorem entailsTyped {j c} (h : Entails mem j c) : SequentTyped j c :=
  have valid (t) (m : t ∈ c::j.2) : Valid j.1.1 t := validOf (h.2.1 t m) (h.2.2.1 t m)
  ⟨h.1,valid c List.mem_cons_self,fun t m => valid t (.tail _ m)⟩

private theorem order {j c} (h : Entails mem j c) : Ordered j.2 := ofSorted h.2.2.2.1
private theorem meaning {j c} (h : Entails mem j c) : Meant mem j c := h.2.2.2.2

theorem assumeRule {p} (ok : h_theory_ok thy) (bool : h_has_type p h_bool_ty) (term : h_term_ok thy.1 p) :
    Entails mem (thy,[p]) p :=
  entailsOf (assumeTyped ok bool term) (List.pairwise_singleton _ _) fun _ _ _ hv => hv.2 p List.mem_cons_self

theorem instTypeRule {c} {e : List (H_type × H_type)} (good : every (h_type_ok thy.1.1) (e.map Prod.fst))
    (h : Entails mem (thy,l) c) : Entails mem (thy,h_TERM_IMAGE (Synth.h_INST e) l) (Synth.h_INST e c) :=
  have t := instTypedRule good (entailsTyped h)
  entailsOf t (imageOrdered _ _) (typeSound good (entailsTyped h) t (meaning h))

/-- A rule with two premises is valid if its conclusion is true whenever
    both premises are. -/
theorem binaryRule {p q c} (bool : h_has_type c h_bool_ty) (term : h_term_ok thy.1 c)
    (step : ∀ i v, IsStructure mem thy.1 i v ∧ termsem mem thy.1.2 i v p = trueSet mem ∧
      termsem mem thy.1.2 i v q = trueSet mem → termsem mem thy.1.2 i v c = trueSet mem)
    (hp : Entails mem (thy,l) p) (hq : Entails mem (thy,r) q) : Entails mem (thy,h_TERM_UNION l r) c :=
  have tp := entailsTyped hp
  have tq := entailsTyped hq
  entailsOf ⟨tp.1,validOf term bool,unionEvery l r tp.2.2 tq.2.2⟩ (merged _ _ (order hp) (order hq)).ordered
    fun i m v ⟨hv,h⟩ =>
      have k := unionTrue tp.2.2 tq.2.2 h
      step i v ⟨structureOf tp.1 m hv,meaning hp i m v ⟨hv,k.1⟩,meaning hq i m v ⟨hv,k.2⟩⟩

variable (st : IsSetTheory mem)
include st

theorem reflRule {t} (ok : h_theory_ok thy) (term : h_term_ok thy.1 t) : Entails mem (thy,[]) (h_equation t t) :=
  entailsOf (reflTyped ok term) .nil (reflSound st (reflTyped ok term))

theorem betaRule {t n a} (ok : h_theory_ok thy) (ty : h_type_ok thy.1.1 a) (term : h_term_ok thy.1 t) :
    Entails mem (thy,[]) (h_equation (.Comb (.Abs (.Var n a) t) (.Var n a)) t) :=
  entailsOf (betaTyped ok ty term) .nil (betaSound st (betaTyped ok ty term))

theorem absRule {x y n a} (free : ¬existsIn (h_VFREE_IN (.Var n a)) l) (ty : h_type_ok thy.1.1 a)
    (h : Entails mem (thy,l) (h_equation x y)) :
    Entails mem (thy,l) (h_equation (.Abs (.Var n a) x) (.Abs (.Var n a) y)) :=
  have t := absTyped ty (entailsTyped h)
  entailsOf t (order h) (absSound st free (entailsTyped h) t (meaning h))

theorem combRule {f g x y} (h : Entails mem (thy,l) (h_equation f g)) (k : Entails mem (thy,r) (h_equation x y))
    (wt : Synth.h_welltyped (.Comb f x)) : Entails mem (thy,h_TERM_UNION l r) (h_equation (.Comb f x) (.Comb g y)) :=
  have t := combTyped (entailsTyped h) (entailsTyped k) wt
  entailsOf t (merged _ _ (order h) (order k)).ordered
    (combSound st (entailsTyped h) (entailsTyped k) t (meaning h) (meaning k))

theorem eqMpRule {p p' q} (h : Entails mem (thy,l) (h_equation p q)) (k : Entails mem (thy,r) p') (same : h_ACONV p p') :
    Entails mem (thy,h_TERM_UNION l r) q :=
  entailsOf (eqMpTyped (entailsTyped h) (entailsTyped k) same) (merged _ _ (order h) (order k)).ordered
    (eqMpSound st (entailsTyped h) (entailsTyped k) same (meaning h) (meaning k))

theorem deductRule {c d} (h : Entails mem (thy,l) c) (k : Entails mem (thy,r) d) :
    Entails mem (thy,h_TERM_UNION (h_TERM_REMOVE d l) (h_TERM_REMOVE c r)) (h_equation c d) :=
  have t := deductTyped (entailsTyped h) (entailsTyped k)
  entailsOf t (merged _ _ (removeOrdered d (order h)) (removeOrdered c (order k))).ordered
    (deductSound st (entailsTyped h) (entailsTyped k) t (meaning h) (meaning k))

theorem instRule {c} {e : Env} (good : GoodEnv thy.1 e) (h : Entails mem (thy,l) c) :
    Entails mem (thy,h_TERM_IMAGE (h_VSUBST e) l) (h_VSUBST e c) :=
  have t := substTypedRule good (entailsTyped h)
  entailsOf t (imageOrdered _ _) (instSound st good (entailsTyped h) t (meaning h))

end Hol2Lean.Candle.Semantics
