import Hol2Lean.Candle.Semantics.Definitions
import Hol2Lean.Candle.Monadic.Proof.Grow

/- A model of a theory grows along every extension without new axioms. The
   initial theory has a model, so such an extension is consistent. This follows
   holExtensionScript.sml and holConsistencyScript.sml. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Monadic.Proof renaming sigOf → sigIn
open Standard hiding image
open Monadic hiding h_tyvars
open Synth (H_type H_term H_update h_typeof h_TYPE_SUBST h_tyvars h_term_ok h_has_type h_type_ok h_theory_ok
  h_equation h_updates h_proves h_types_of_upd h_consts_of_upd h_axexts_of_upd h_conexts_of_upd h_extends h_init_ctxt)

variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

theorem updateSound (st : IsSetTheory mem) {c u} (step : h_updates u c) (ok : TheoryValid c)
    (new : ∀ p, u ≠ .NewAxiom p) : SoundUpdate mem c u :=
  step (fun u c => h_updates u c → TheoryValid c → (∀ p, u ≠ .NewAxiom p) → SoundUpdate mem c u)
    ⟨fun _ p _ _ _ no => absurd rfl (no p),
     fun _ _ _ h step ok _ => newConstantSound ok h.1 h.2 step,
     fun _ _ _ h step ok _ => specificationSound st ok step h.1
       (fun q m => h.2.1 q.2 (List.mem_map.mpr ⟨q,m,rfl⟩))
       (fun q m => h.2.2.2.1 q.1 (List.mem_map.mpr ⟨q,m,rfl⟩)) h.2.2.2.2,
     fun _ _ _ h step ok _ => newTypeSound st ok h step,
     fun _ _ _ _ _ _ h step ok _ =>
       typeDefinitionSound st ok step h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩ step ok new

theorem extendsMem {c d : Ctx} (h : h_extends d c) : ∀ u ∈ c, u ∈ d :=
  match h with
  | .refl => fun _ m => m
  | .head ⟨_,e,_⟩ rest => fun u m => e ▸ .tail _ (extendsMem rest u m)

theorem extendsOk {c d : Ctx} (h : h_extends d c) (ok : TheoryValid c) : TheoryValid d :=
  match h with
  | .refl => ok
  | .head ⟨_,e,step⟩ rest => e ▸ updatesValid step (extendsOk rest ok)

theorem extendsWithin {c d : Ctx} (h : h_extends d c) : Within (sigIn c) (sigIn d) :=
  match h with
  | .refl => ⟨fun _ _ h => h,fun _ _ h => h⟩
  | .head ⟨_,e,step⟩ rest =>
    have w := extendsWithin rest
    have s := within step
    e ▸ ⟨fun n k h => s.1 n k (w.1 n k h),fun n a h => s.2 n a (w.2 n a h)⟩

/-- Every model of the first theory grows to a model of the second that
    agrees with it on the old signature, provided no axiom is new. -/
theorem extendsSound (st : IsSetTheory mem) {c : Ctx} (ok : TheoryValid c) {i : Interp U} (m : Models mem i (theoryOf c)) :
    ∀ {d : Ctx}, h_extends d c → (∀ p, H_update.NewAxiom p ∈ d → H_update.NewAxiom p ∈ c) →
      ∃ i', EqualOn (sigIn c) i i' ∧ Models mem i' (theoryOf d)
  | _, .refl, _ => ⟨i,equalRefl _ _,m⟩
  | _, .head (y := b) ⟨u,e,step⟩ rest, old => by
    subst e
    obtain ⟨j,same,mj⟩ := extendsSound st ok m rest fun p h => old p (.tail _ h)
    have okb := extendsOk rest ok
    by_cases new : ∀ p, u ≠ .NewAxiom p
    · obtain ⟨k,more,mk⟩ := updateSound st step okb new j mj
      exact ⟨k,same.trans (extendsWithin rest) more,mk⟩
    · obtain ⟨p,e⟩ := Classical.not_forall.mp new
      have e := Classical.not_not.mp e
      subst e
      have here : p ∈ (b.map fun x => h_axexts_of_upd x ++ h_conexts_of_upd x).flatten :=
        List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,extendsMem rest _ (old p List.mem_cons_self),rfl⟩,List.mem_cons_self⟩
      refine ⟨j,same,modelExtends okb step mj (equalRefl _ _) ⟨mj.1,mj.2.1⟩ fun t ht => ?_⟩
      cases List.mem_singleton.mp (show t ∈ [p] from ht)
      exact mj.2.2 p here

/- The initial theory. -/

/-- The standard interpretation of bool, fun and equality. -/
noncomputable def standard (mem : U → U → Prop) : Interp U :=
  (fun n l => match l with
    | [a,b] => if n = lit "fun" then funspace mem a b else two mem
    | _ => two mem,
   fun _ l => equality mem l)

theorem initialModel (st : IsSetTheory mem) : Models mem (standard mem) (theoryOf h_init_ctxt) := by
  have types : IsStdTypes mem (standard mem).1 := ⟨fun a b => by
    change (if lit "fun" = lit "fun" then funspace mem a b else two mem) = _
    exact ite_eq_left rfl,rfl⟩
  refine ⟨⟨fun n k h l hl => ?_,fun n a h τ hτ => ?_⟩,⟨types,fun _ _ => rfl⟩,fun _ h => nomatch h⟩
  · match l, hl with
    | [], _ | [_], _ | _::_::_::_, _ => exact twoInhabited st
    | [a,b], hl =>
      by_cases e : n = lit "fun"
      · exact (congrArg (inhabited mem) (ite_eq_left e)).mpr (funspaceInhabited st (hl.2 b (.tail _ List.mem_cons_self)))
      · exact (congrArg (inhabited mem) (ite_eq_right e)).mpr (twoInhabited st)
  · have h : firstBinding [(lit "=",eqTy (.Tyvar (lit "A")))] n a := h
    rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
    · rw [eqVars, eqTy, typesemFun types, typesemFun types, typesemBool types]
      have e : typesem (standard mem).1 τ (.Tyvar (lit "A")) = τ (lit "A") := typesem.eq_1 _ _ _
      rw [e]
      exact abstractMem st fun x _ => abstractMem st fun y _ => booleanMem st _
    · exact nomatch h

/- Consistency. -/

/-- A theory is consistent if it proves x = x but not x = y, where x and y
    are distinct variables of type bool. -/
def Consistent (thy : Thy) :=
  h_proves (thy,[]) (h_equation (.Var (lit "x") h_bool_ty) (.Var (lit "x") h_bool_ty)) ∧
  ¬h_proves (thy,[]) (h_equation (.Var (lit "x") h_bool_ty) (.Var (lit "y") h_bool_ty))

theorem modelConsistent (st : IsSetTheory mem) {thy : Thy} (ok : h_theory_ok thy) {i : Interp U}
    (m : Models mem i thy) : Consistent thy := by
  have boolOk : h_type_ok thy.1.1 h_bool_ty :=
    Eq.mpr (Synth.Syntax.type_ok_def.2 _ _ _) ⟨ok.2.2.2.1,fun _ h => nomatch h⟩
  refine ⟨Synth.Syntax.proves_rules.2.2.2.2.2.2.2.2.1 _ thy ⟨ok,boolOk⟩,fun h => ?_⟩
  obtain ⟨σ,hv⟩ := someVal m.1 (τ := fun _ => two mem) fun _ => twoInhabited st
  have put {σ n b} (hv : IsValuation mem thy.1.1 i.1 (fun _ => two mem,σ)) (hb : mem b (two mem)) :
      IsValuation mem thy.1.1 i.1 (fun _ => two mem,update (n,h_bool_ty) b σ) :=
    valUpdate hv (by rw [typesemBool m.2.1.1]; exact hb)
  have hw := put (n := lit "x") (put (n := lit "y") hv ((memBoolset st).mpr (.inr rfl))) ((memBoolset st).mpr (.inl rfl))
  have s := provesSound st h
  have e := (equationTrue st (structureOf ok m hw) (s.2.1 _ List.mem_cons_self)).mp
    (s.2.2.2.2 i m _ ⟨hw,fun _ h => nomatch h⟩)
  have other : (lit "x",h_bool_ty) ≠ (lit "y",h_bool_ty) := fun e => absurd (congrArg Prod.fst e) (by decide)
  exact trueNeFalse st ((updSame _ _ _).symm.trans (e.trans ((updOther other _ _).trans (updSame _ _ _))))

theorem extensionConsistent (st : IsSetTheory mem) {c} (ext : h_extends c h_init_ctxt)
    (none : ∀ p, H_update.NewAxiom p ∉ c) : Consistent (theoryOf c) :=
  have ⟨_,_,m⟩ := extendsSound st initial (initialModel st) ext fun p h => absurd h (none p)
  modelConsistent st (extendsOk ext initial) m

/- A set theory. A natural number codes the finite set of the positions of its
   binary ones. IsSetTheory does not ask for an infinite set. -/

def inBits (a b : Nat) : Prop := b.testBit a = true

private theorem bitsBelow {a x : Nat} (h : inBits a x) : a < x :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

private theorem collect (Q : Nat → Prop) : ∀ n, ∃ m, ∀ a, inBits a m ↔ a < n ∧ Q a
  | 0 => ⟨0,fun a => ⟨fun h => absurd h (by simp [inBits]),fun h => absurd h.1 (Nat.not_lt_zero a)⟩⟩
  | n+1 => by
    obtain ⟨m,h⟩ := collect Q n
    by_cases q : Q n
    · refine ⟨m ||| 2^n,fun a => ?_⟩
      rw [inBits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      refine (or_congr_left (h a)).trans ⟨fun k => k.elim (fun k => ⟨by omega,k.2⟩) fun e => ⟨by omega,e ▸ q⟩,fun k => ?_⟩
      by_cases e : n = a
      · exact .inr e
      · exact .inl ⟨by omega,k.2⟩
    · refine ⟨m,fun a => (h a).trans ⟨fun k => ⟨by omega,k.2⟩,fun k => ⟨?_,k.2⟩⟩⟩
      have : a ≠ n := fun e => q (e ▸ k.2)
      omega

theorem finiteSets : IsSetTheory inBits := by
  have bounded (Q : Nat → Prop) (n) (h : ∀ a, Q a → a < n) : ∃ m, ∀ a, inBits a m ↔ Q a :=
    (collect Q n).elim fun m k => ⟨m,fun a => (k a).trans ⟨And.right,fun q => ⟨h a q,q⟩⟩⟩
  refine ⟨fun x y => ⟨fun e _ => e ▸ .rfl,fun h => Nat.eq_of_testBit_eq fun a => Bool.eq_iff_iff.mpr (h a)⟩,?_,?_,?_,?_⟩
  · have h (x) : ∃ f : (Nat → Prop) → Nat, ∀ P a, inBits a (f P) ↔ inBits a x ∧ P a :=
      Classical.skolem.mp fun P => bounded _ x fun a k => bitsBelow k.1
    exact Classical.skolem.mp h
  · refine Classical.skolem.mp fun x => bounded (fun a => ∀ b, inBits b a → inBits b x) (x+1) fun a h => ?_
    have e : a &&& x = a := Nat.eq_of_testBit_eq fun b => by
      rw [Nat.testBit_and]
      cases k : a.testBit b
      · rfl
      · exact h b k
    exact Nat.lt_succ_of_le (e ▸ Nat.and_le_right)
  · exact Classical.skolem.mp fun x => bounded (fun a => ∃ b, inBits a b ∧ inBits b x) x
      fun a ⟨b,h,k⟩ => Nat.lt_trans (bitsBelow h) (bitsBelow k)
  · have h (x) : ∃ f : Nat → Nat, ∀ y a, inBits a (f y) ↔ a = x ∨ a = y :=
      Classical.skolem.mp fun y => bounded _ (x+y+1) fun a k => by omega
    exact Classical.skolem.mp h

/-- Extending the initial theory without axioms never makes it inconsistent.
    No assumption about sets remains. -/
theorem consistent {c} (ext : h_extends c h_init_ctxt) (none : ∀ p, H_update.NewAxiom p ∉ c) : Consistent (theoryOf c) :=
  extensionConsistent finiteSets ext none

end Hol2Lean.Candle.Semantics
