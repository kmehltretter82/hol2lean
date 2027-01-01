import Hol2Lean.Candle.Semantics.Soundness
import Hol2Lean.Candle.Monadic.Proof.Definitions

/- Enlarging a theory keeps the meaning of its terms. A model of the old theory
   that also interprets the new declarations is a model of the new theory.
   This follows holSemanticsExtraScript.sml and holExtensionScript.sml. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Monadic.Proof renaming sigOf → sigIn
open Standard hiding image
open Monadic hiding h_tyvars
open Synth (H_type H_term H_update h_typeof h_TYPE_SUBST h_tyvars h_tvars h_term_ok h_has_type h_type_ok
  h_is_std_sig h_VFREE_IN h_updates h_types_of_upd h_consts_of_upd h_axexts_of_upd h_conexts_of_upd)

variable {U : Type u}

/- Type variables. -/

theorem memTyvars (n l x) : x ∈ h_tyvars (.Tyapp n l) ↔ ∃ a ∈ l, x ∈ h_tyvars a := by
  rw [Synth.Syntax.tyvars_def.2]
  induction l with
  | nil => exact ⟨nofun,fun ⟨_,m,_⟩ => nomatch m⟩
  | cons a l ih =>
    refine (memUnion x _ _).trans ⟨fun h => h.elim (fun h => ⟨a,List.mem_cons_self,h⟩) fun h => ?_,fun ⟨b,m,h⟩ => ?_⟩
    · obtain ⟨b,m,h⟩ := ih.mp h; exact ⟨b,.tail _ m,h⟩
    · rcases List.mem_cons.mp m with rfl | m
      · exact .inl h
      · exact .inr (ih.mpr ⟨b,m,h⟩)

theorem varSelf (x) : x ∈ h_tyvars (.Tyvar x) := by rw [Synth.Syntax.tyvars_def.1]; exact List.mem_cons_self
theorem varOnly {x y} (h : x ∈ h_tyvars (.Tyvar y)) : x = y := by
  rw [Synth.Syntax.tyvars_def.1] at h; exact List.mem_singleton.mp h

theorem substVarsIn {j : TySubst} {v x} (hx : x ∈ h_tyvars (h_TYPE_SUBST j (.Tyvar v))) :
    ∀ b, v ∈ h_tyvars b → x ∈ h_tyvars (h_TYPE_SUBST j b) :=
  Synth.type_induct (fun _ m => varOnly m ▸ hx) fun n l ih m => by
    obtain ⟨a,ha,m⟩ := (memTyvars n l v).mp m
    rw [Synth.Syntax.TYPE_SUBST_def.2]
    exact (memTyvars _ _ _).mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,ih a ha m⟩

theorem substArgsOk {ts : FMap MLString Nat} {j : TySubst} : ∀ b, h_type_ok ts (h_TYPE_SUBST j b) →
    ∀ v ∈ h_tyvars b, h_type_ok ts (h_TYPE_SUBST j (.Tyvar v)) :=
  Synth.type_induct (fun _ ok _ m => varOnly m ▸ ok) fun n l ih ok v m => by
    obtain ⟨a,ha,m⟩ := (memTyvars n l v).mp m
    rw [Synth.Syntax.TYPE_SUBST_def.2] at ok
    exact ih a ha ((Eq.mp (Synth.Syntax.type_ok_def.2 _ _ _) ok).2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) v m

theorem typeofVars {s : Sig} : ∀ {t}, h_term_ok s t → ∀ x ∈ h_tyvars (h_typeof t), x ∈ h_tvars t
  | .Var .., _, _, h | .Const .., _, _, h => h
  | .Comb f y, ok, x, h => by
    obtain ⟨a,b,ef,_,e⟩ := combTypes ok
    rw [e] at h
    rw [Synth.Syntax.tvars_def.2.2.1]
    refine (memUnion x _ _).mpr (.inl (typeofVars ((Synth.Syntax.term_ok_def.2.2.1 s f y).mp ok).1 x ?_))
    rw [ef]
    exact (memTyvars _ _ _).mpr ⟨b,.tail _ List.mem_cons_self,h⟩
  | .Abs v b, ok, x, h => by
    obtain ⟨n,a,rfl,_,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp ok
    rw [Synth.Syntax.tvars_def.2.2.2]
    refine (memUnion x _ _).mpr ?_
    obtain ⟨d,m,k⟩ := (memTyvars _ _ _).mp h
    rcases List.mem_cons.mp m with rfl | m
    · exact .inl k
    · exact .inr (typeofVars hb x (List.mem_singleton.mp m ▸ k))

/-- Sorted variable lists are determined by their elements. -/
theorem sortSame {l k : List MLString} (h : ∀ x, x ∈ l ↔ x ∈ k) :
    (stringSort (l.map MLString.bytes)).map MLString.implode = (stringSort (k.map MLString.bytes)).map MLString.implode := by
  refine congrArg _ (increasingEq (stringSortIncreasing _) (stringSortIncreasing _) fun x => ?_)
  rw [stringSortMember, stringSortMember, List.mem_map, List.mem_map]
  exact ⟨fun ⟨a,m,e⟩ => ⟨a,(h a).mp m,e⟩,fun ⟨a,m,e⟩ => ⟨a,(h a).mpr m,e⟩⟩

theorem memParameters (p x) : x ∈ parameters p ↔ x ∈ h_tvars p := by
  constructor
  · intro m
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp ((stringSortMember _ _).mp k)
    exact h
  · intro m
    exact List.mem_map.mpr ⟨x.bytes,(stringSortMember _ _).mpr (List.mem_map.mpr ⟨x,m,rfl⟩),rfl⟩

variable [Nonempty U] {mem : U → U → Prop}

/-- Only the values of the type variables that occur in a term matter. -/
theorem termTyvars {s : Sig} (std : h_is_std_sig s) (i : Interp U) {τ τ'} : ∀ t (σ : TmVal U), h_term_ok s t →
    (∀ x ∈ h_tvars t, τ' x = τ x) → termsem mem s.2 i (τ',σ) t = termsem mem s.2 i (τ,σ) t
  | .Var .., _, _, _ => rfl
  | .Const n a, σ, ok, h => by
    obtain ⟨b,hb,_,j,rfl⟩ := (Synth.Syntax.term_ok_def.2.1 s n a).mp ok
    change instanceOf _ _ _ _ _ = instanceOf _ _ _ _ _
    rw [instanceEq hb, instanceEq hb]
    exact congrArg _ (List.map_congr_left fun v m => typesemVars _ fun x k =>
      h x (substVarsIn k b ((memSorted b v).mp m)))
  | .Comb f x, σ, ok, h => by
    have k := (Synth.Syntax.term_ok_def.2.2.1 s f x).mp ok
    rw [Synth.Syntax.tvars_def.2.2.1] at h
    exact applyEq (termTyvars std i f σ k.1 fun x m => h x ((memUnion x _ _).mpr (.inl m)))
      (termTyvars std i x σ k.2.1 fun x m => h x ((memUnion x _ _).mpr (.inr m)))
  | .Abs v b, σ, ok, h => by
    obtain ⟨n,a,rfl,_,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp ok
    rw [Synth.Syntax.tvars_def.2.2.2] at h
    have right (x) (m : x ∈ h_tvars b) := h x ((memUnion x _ _).mpr (.inr m))
    change abstract mem (typesem i.1 τ' a) (typesem i.1 τ' (h_typeof b)) _ = abstract mem _ _ _
    rw [typesemVars a fun x m => h x ((memUnion x _ _).mpr (.inl m)),
      typesemVars _ fun x m => right x (typeofVars hb x m)]
    exact congrArg _ (funext fun m => termTyvars std i b _ hb right)

/- Agreement on a signature. -/

/-- i' interprets every name of the signature as i does. -/
def EqualOn (s : Sig) (i i' : Interp U) :=
  (∀ n, fdom s.1 n → i'.1 n = i.1 n) ∧ ∀ n, fdom s.2 n → i'.2 n = i.2 n

omit [Nonempty U] in
theorem equalRefl (s) (i : Interp U) : EqualOn s i i := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

def Within (s s' : Sig) := (∀ n k, s.1.val n k → s'.1.val n k) ∧ ∀ n a, s.2.val n a → s'.2.val n a

omit [Nonempty U] in
theorem EqualOn.trans {s s' : Sig} {i j k : Interp U} (w : Within s s') (h : EqualOn s i j) (h' : EqualOn s' j k) :
    EqualOn s i k :=
  ⟨fun n m => (h'.1 n (m.elim fun _ e => ⟨_,w.1 _ _ e⟩)).trans (h.1 n m),
   fun n m => (h'.2 n (m.elim fun _ e => ⟨_,w.2 _ _ e⟩)).trans (h.2 n m)⟩

omit [Nonempty U] in
theorem typeSame {s : Sig} {i i' : Interp U} (h : EqualOn s i i') (τ a) (ok : h_type_ok s.1 a) :
    typesem i'.1 τ a = typesem i.1 τ a := typesemSig a ok fun n _ e => h.1 n ⟨_,e⟩

theorem termSame {s s' : Sig} (std : h_is_std_sig s) (w : Within s s') {i i' : Interp U} (h : EqualOn s i i') (τ) :
    ∀ t (σ : TmVal U), h_term_ok s t → termsem mem s'.2 i' (τ,σ) t = termsem mem s.2 i (τ,σ) t
  | .Var .., _, _ => rfl
  | .Const n a, σ, ok => by
    obtain ⟨b,hb,ha,j,rfl⟩ := (Synth.Syntax.term_ok_def.2.1 s n a).mp ok
    have entry := (flookup_eq _ _ _).mp hb
    change instanceOf _ _ _ _ _ = instanceOf _ _ _ _ _
    rw [instanceEq hb, instanceEq ((flookup_eq _ _ _).mpr (w.2 _ _ entry)), h.2 n ⟨_,entry⟩]
    exact congrArg _ (List.map_congr_left fun v m => typeSame h τ _ (substArgsOk b ha v ((memSorted b v).mp m)))
  | .Comb f x, σ, ok =>
    have k := (Synth.Syntax.term_ok_def.2.2.1 s f x).mp ok
    applyEq (termSame std w h τ f σ k.1) (termSame std w h τ x σ k.2.1)
  | .Abs v b, σ, ok => by
    obtain ⟨n,a,rfl,ha,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp ok
    change abstract mem (typesem i'.1 τ a) (typesem i'.1 τ (h_typeof b)) _ = abstract mem _ _ _
    rw [typeSame h τ a ha, typeSame h τ _ (typeOk std hb)]
    exact congrArg _ (funext fun m => termSame std w h τ b _ hb)

omit [Nonempty U] in
theorem valRestrict {s s' : Sig} (types : ∀ a, h_type_ok s.1 a → h_type_ok s'.1 a) {i i' : Interp U}
    (h : EqualOn s i i') {v} (hv : IsValuation mem s'.1 i'.1 v) : IsValuation mem s.1 i.1 v :=
  ⟨hv.1,fun n a ok => typeSame h v.1 a ok ▸ hv.2 n a (types a ok)⟩

/-- Every type valuation extends to a valuation. -/
theorem someVal {s : Sig} {i : Interp U} (hi : IsInterpretation mem s i) {τ} (hτ : IsTypeValuation mem τ) :
    ∃ σ, IsValuation mem s.1 i.1 (τ,σ) := by
  refine ⟨fun p => Classical.epsilon fun x => mem x (typesem i.1 τ p.2),hτ,fun n a ok => ?_⟩
  exact Classical.epsilon_spec (typesemInhabited hτ hi.1 a ok)

/- Contexts. -/

omit [Nonempty U] in
theorem firstApp {xs ys : List (MLString × α)} {n a} (h : firstBinding (xs ++ ys) n a) :
    (n,a) ∈ xs ∨ firstBinding ys n a := by
  induction xs with
  | nil => exact .inr h
  | cons p xs ih =>
    rcases h with ⟨e,e'⟩ | ⟨_,h⟩
    · exact .inl (by rw [e, e']; exact List.mem_cons_self)
    · exact (ih h).imp (.tail _) id

theorem within {c u} (step : h_updates u c) : Within (sigIn c) (sigIn (u::c)) := bindings step

theorem stdSame {s : Sig} (std : h_is_std_sig s) {i i' : Interp U} (h : IsStdTypes mem i.1) (same : EqualOn s i i') :
    IsStdTypes mem i'.1 := by
  refine ⟨fun a b => ?_,?_⟩
  · rw [same.1 (lit "fun") ⟨_,(flookup_eq _ _ _).mp std.1⟩]; exact h.1 a b
  · rw [same.1 (lit "bool") ⟨_,(flookup_eq _ _ _).mp std.2.1⟩]; exact h.2

/-- An interpretation that agrees with a model on the old signature and
    interprets the new declarations is standard and interprets the new one. -/
theorem interpExtends {c u} (ok : TheoryValid c) {i i' : Interp U}
    (m : Models mem i (theoryOf c)) (same : EqualOn (sigIn c) i i')
    (types : ∀ p ∈ h_types_of_upd u, ∀ l : List U, l.length = p.2 → every (inhabited mem) l → inhabited mem (i'.1 p.1 l))
    (consts : ∀ p ∈ h_consts_of_upd u, ∀ τ : TyVal U, IsTypeValuation mem τ →
      mem (i'.2 p.1 ((sortedVars p.2).map τ)) (typesem i'.1 τ p.2)) :
    IsInterpretation mem (sigIn (u::c)) i' ∧ IsStdInterpretation mem i' := by
  have std := ok.2.2
  refine ⟨⟨fun n k e l hl => ?_,fun n a e τ hτ => ?_⟩,stdSame std m.2.1.1 same,fun τ hτ => ?_⟩
  · rcases firstApp (xs := h_types_of_upd u) e with m' | e
    · exact types _ m' l hl.1 hl.2
    · rw [same.1 n ⟨_,e⟩]; exact m.1.1 n k e l hl
  · rcases firstApp (xs := h_consts_of_upd u) e with m' | e
    · exact consts _ m' τ hτ
    · rw [same.2 n ⟨_,e⟩, typeSame same τ a (ok.1 a ⟨n,e⟩)]; exact m.1.2 n a e τ hτ
  · rw [same.2 (lit "=") ⟨_,(flookup_eq _ _ _).mp std.2.2⟩]; exact m.2.1.2 τ hτ

/-- It is a model if the new axioms and definitions hold as well. -/
theorem modelExtends {c u} (ok : TheoryValid c) (step : h_updates u c) {i i' : Interp U}
    (m : Models mem i (theoryOf c)) (same : EqualOn (sigIn c) i i')
    (new : IsInterpretation mem (sigIn (u::c)) i' ∧ IsStdInterpretation mem i')
    (laws : ∀ t ∈ h_axexts_of_upd u ++ h_conexts_of_upd u, Satisfies mem i' (sigIn (u::c),[],t)) :
    Models mem i' (theoryOf (u::c)) := by
  refine ⟨new.1,new.2,fun p h => ?_⟩
  rcases List.mem_append.mp (show p ∈ (h_axexts_of_upd u ++ h_conexts_of_upd u) ++
      (c.map fun x => h_axexts_of_upd x ++ h_conexts_of_upd x).flatten from h) with h | h
  · exact laws p h
  · intro v ⟨hv,_⟩
    have old := m.2.2 p h v ⟨valRestrict (s := sigIn c) (s' := sigIn (u::c)) (liftType step) same hv,fun _ k => nomatch k⟩
    exact (termSame ok.2.2 (within step) same v.1 p v.2 (ok.2.1 p h).1).trans old

/-- The update has a model for every model of the old theory, and the two
    agree on everything that was there before. -/
def SoundUpdate (mem : U → U → Prop) (c : Ctx) (u : H_update) := ∀ i, Models mem i (theoryOf c) →
  ∃ i', EqualOn (sigIn c) i i' ∧ Models mem i' (theoryOf (u::c))

/-- The values of the type arguments, as an assignment to the variables. -/
noncomputable def assign (mem : U → U → Prop) : List MLString → List U → TyVal U
  | v::vs, x::l => fun w => if w = v then x else assign mem vs l w
  | _, _ => fun _ => two mem

theorem assignMap (τ : TyVal U) : ∀ vs, ∀ v ∈ vs, assign mem vs (vs.map τ) v = τ v
  | w::vs, v, h => by
    by_cases e : v = w
    · rw [e]; exact ite_eq_left rfl
    · exact (ite_eq_right e).trans (assignMap τ vs v ((List.mem_cons.mp h).resolve_left e))

theorem twoInhabited (st : IsSetTheory mem) : inhabited mem (two mem) := ⟨_,(memBoolset st).mpr (.inl rfl)⟩

theorem assignVal (st : IsSetTheory mem) : ∀ vs (l : List U), every (inhabited mem) l → IsTypeValuation mem (assign mem vs l)
  | [], _, _, _ => twoInhabited st
  | _::_, [], _, _ => twoInhabited st
  | v::vs, x::l, h, w => by
    by_cases e : w = v
    · exact (congrArg (inhabited mem) (ite_eq_left e)).mpr (h x List.mem_cons_self)
    · exact (congrArg (inhabited mem) (ite_eq_right e)).mpr (assignVal st vs l (fun y m => h y (.tail _ m)) w)

theorem newConstantSound {c n a} (ok : TheoryValid c) (fresh : ¬fdom (sigIn c).2 n) (ty : h_TYPE c a)
    (step : h_updates (.NewConst n a) c) : SoundUpdate mem c (.NewConst n a) := fun i m => by
  let value (l : List U) : U := Classical.epsilon fun x => mem x (typesem i.1 (assign mem (sortedVars a) l) a)
  have same : EqualOn (sigIn c) i (i.1,update n value i.2) :=
    ⟨fun _ _ => rfl,fun k h => updOther (by intro e; subst e; exact fresh h) _ _⟩
  refine ⟨_,same,modelExtends ok step m same (interpExtends ok m same (fun _ h => nomatch h) ?_) fun _ h => nomatch h⟩
  intro p hp τ hτ
  cases List.mem_singleton.mp hp
  change mem (update n value i.2 n _) _
  rw [updSame]
  have e : typesem i.1 (assign mem (sortedVars a) ((sortedVars a).map τ)) a = typesem i.1 τ a :=
    typesemVars a fun x k => assignMap τ _ x ((memSorted a x).mpr k)
  have h := typesemInhabited hτ m.1.1 a ty
  rw [← e] at h
  exact e ▸ Classical.epsilon_spec h

theorem newTypeSound (st : IsSetTheory mem) {c n k} (ok : TheoryValid c) (fresh : ¬fdom (sigIn c).1 n)
    (step : h_updates (.NewType n k) c) : SoundUpdate mem c (.NewType n k) := fun i m => by
  have same : EqualOn (sigIn c) i (update n (fun _ => two mem) i.1,i.2) :=
    ⟨fun k h => updOther (by intro e; subst e; exact fresh h) _ _,fun _ _ => rfl⟩
  refine ⟨_,same,modelExtends ok step m same (interpExtends ok m same ?_ fun _ h => nomatch h) fun _ h => nomatch h⟩
  intro p hp l _ _
  cases List.mem_singleton.mp hp
  change inhabited mem (update n _ i.1 n l)
  rw [updSame]
  exact twoInhabited st

end Hol2Lean.Candle.Semantics
