import Hol2Lean.Candle.Semantics.Terms
import Hol2Lean.Candle.Monadic.Proof.Contracts

/- Every provable sequent holds in every model, after holSoundnessScript.sml. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Standard hiding image
open Monadic hiding h_tyvars
open Synth (H_type H_term h_typeof h_TYPE_SUBST h_term_ok h_has_type h_type_ok h_VFREE_IN h_VSUBST h_ACONV
  h_equation h_proves h_TERM_UNION h_TERM_REMOVE h_TERM_IMAGE h_theory_ok h_ORDA)

/- The three operations on hypothesis lists lose no hypothesis, up to alpha
   equivalence. -/

theorem unionKeeps : ∀ l r t, t ∈ l ∨ t ∈ r → ∃ u ∈ h_TERM_UNION l r, h_ACONV u t
  | [], r, t, h => by
    rw [h_TERM_UNION]; exact h.elim nofun fun h => ⟨t,h,alphaRefl t⟩
  | x::l, [], t, h => by
    rw [h_TERM_UNION]; exact h.elim (fun h => ⟨t,h,alphaRefl t⟩) nofun
  | x::l, y::r, t, h => by
    have under {z k} (q : ∃ u ∈ k, h_ACONV u t) : ∃ u ∈ z::k, h_ACONV u t :=
      q.elim fun u q => ⟨u,.tail _ q.1,q.2⟩
    rw [h_TERM_UNION]
    simp only [letIn]
    cases c : h_ORDA [] x y with
    | eq =>
      rw [pick rfl]
      rcases h with h | h <;> rcases List.mem_cons.mp h with rfl | h
      · exact ⟨t,List.mem_cons_self,alphaRefl t⟩
      · exact under (unionKeeps l r t (.inl h))
      · exact ⟨x,List.mem_cons_self,(cmpEq _ _).mp c⟩
      · exact under (unionKeeps l r t (.inr h))
    | lt =>
      rw [skip (by decide), pick rfl]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨t,List.mem_cons_self,alphaRefl t⟩
        · exact under (unionKeeps l (y::r) t (.inl h))
      · exact under (unionKeeps l (y::r) t (.inr h))
    | gt =>
      rw [skip (by decide), skip (by decide)]
      rcases h with h | h
      · exact under (unionKeeps (x::l) r t (.inl h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨t,List.mem_cons_self,alphaRefl t⟩
        · exact under (unionKeeps (x::l) r t (.inr h))
termination_by l r => l.length + r.length

theorem removeKeeps (x) : ∀ l t, t ∈ l → ¬h_ACONV x t → t ∈ h_TERM_REMOVE x l
  | y::l, t, h, ne => by
    rw [h_TERM_REMOVE]
    simp only [letIn]
    cases c : h_ORDA [] x y with
    | gt =>
      rw [pick rfl]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact .tail _ (removeKeeps x l t h ne)
    | eq =>
      rw [skip (by decide), pick rfl]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd ((cmpEq _ _).mp c) ne
      · exact h
    | lt => rw [skip (by decide), skip (by decide)]; exact h

theorem imageKeeps (f : H_term → H_term) : ∀ l t, t ∈ l → ∃ u ∈ h_TERM_IMAGE f l, h_ACONV u (f t)
  | x::l, t, h => by
    rw [h_TERM_IMAGE]
    rcases List.mem_cons.mp h with rfl | h
    · exact unionKeeps _ _ _ (.inl List.mem_cons_self)
    · obtain ⟨u,m,a⟩ := imageKeeps f l t h
      obtain ⟨w,m,b⟩ := unionKeeps [f x] (h_TERM_IMAGE f l) u (.inr m)
      exact ⟨w,m,(cmpEq _ _).mp ((cmpSame ((cmpEq _ _).mpr b) _).trans ((cmpEq _ _).mpr a))⟩

variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

/-- The conclusion holds in every model of the theory that satisfies the
    hypotheses. This is the semantic part of Entails. -/
def Meant (mem : U → U → Prop) (j : Thy × List H_term) (c : H_term) :=
  ∀ i, Models mem i j.1 → Satisfies mem i (j.1.1,j.2,c)

theorem trueAlpha {s : FMap MLString H_type} {i : Interp U} {v x y} (h : h_ACONV x y) (hx : Bound x) (hy : Bound y)
    (e : termsem mem s i v x = trueSet mem) : termsem mem s i v y = trueSet mem := (alphaSem h hx hy).symm.trans e

private theorem validBound {s t} (h : Valid s t) : Bound t := boundOf h.ok

theorem unionTrue {s : Sig} {i : Interp U} {v l r} (hl : every (Valid s) l) (hr : every (Valid s) r)
    (h : every (fun t => termsem mem s.2 i v t = trueSet mem) (h_TERM_UNION l r)) :
    every (fun t => termsem mem s.2 i v t = trueSet mem) l ∧
      every (fun t => termsem mem s.2 i v t = trueSet mem) r := by
  have all (t) (m : t ∈ l ∨ t ∈ r) : termsem mem s.2 i v t = trueSet mem := by
    obtain ⟨u,mu,a⟩ := unionKeeps l r t m
    exact trueAlpha a (validBound (unionEvery l r hl hr u mu)) (validBound (m.elim (hl t) (hr t))) (h u mu)
  exact ⟨fun t m => all t (.inl m),fun t m => all t (.inr m)⟩

private theorem imageTrue {s : Sig} {i : Interp U} {v l} {f : H_term → H_term} (hl : every (Valid s) (h_TERM_IMAGE f l))
    (hf : ∀ t ∈ l, Bound (f t)) (h : every (fun t => termsem mem s.2 i v t = trueSet mem) (h_TERM_IMAGE f l)) :
    ∀ t ∈ l, termsem mem s.2 i v (f t) = trueSet mem := fun t m => by
  obtain ⟨u,mu,a⟩ := imageKeeps f l t m
  exact trueAlpha a (validBound (hl u mu)) (hf t m) (h u mu)

theorem boolSem (st : IsSetTheory mem) {s : Sig} {i : Interp U} {v t} (h : IsStructure mem s i v) (ok : Valid s t) :
    termsem mem s.2 i v t = trueSet mem ∨ termsem mem s.2 i v t = falseSet mem := by
  have m := termMem st h.2.2.1 h.2.1.1 t v.2 h.2.2.2 ok.ok
  have e : h_typeof t = h_bool_ty := readTypeInj ((readTypeof t).trans ok.type)
  rw [e, typesemBool h.2.1.1] at m
  exact (memBoolset st).mp m

private theorem truthEq (st : IsSetTheory mem) {a b : U} (ha : a = trueSet mem ∨ a = falseSet mem)
    (hb : b = trueSet mem ∨ b = falseSet mem) (h : a = trueSet mem ↔ b = trueSet mem) : a = b := by
  rcases ha with rfl | rfl
  · exact (h.mp rfl).symm
  · rcases hb with rfl | rfl
    · exact absurd (h.mpr rfl) (Ne.symm (trueNeFalse st))
    · rfl

theorem envTypes {s : Sig} {e : Env} (good : GoodEnv s e) : TypedEnv e := fun u w k =>
  have ⟨x,a,q,t,_⟩ := good w u k
  ⟨x,a,q,readTypeInj ((readTypeof u).trans (inspectType (readHas t)).1)⟩

/- The ten rules. -/

section
variable (st : IsSetTheory mem)
include st

theorem absSound {thy : Thy} {l : List H_term} {x y n a} (free : ¬existsIn (h_VFREE_IN (.Var n a)) l)
    (old : SequentTyped (thy,l) (h_equation x y))
    (new : SequentTyped (thy,l) (h_equation (.Abs (.Var n a) x) (.Abs (.Var n a) y)))
    (h : Meant mem (thy,l) (h_equation x y)) :
    Meant mem (thy,l) (h_equation (.Abs (.Var n a) x) (.Abs (.Var n a) y)) := fun i m v ⟨hv,hl⟩ => by
  have str := structureOf old.1 m hv
  refine (equationTrue st str new.2.1.ok).mpr ?_
  have p := eqParts old.2.1.ok
  refine abstractEq st fun z hz => ?_
  have hw := valUpdate (x := n) hv hz
  refine ⟨termMem st str.2.2.1 str.2.1.1 x _ hw p.1,termMem st str.2.2.1 str.2.1.1 y _ hw p.2.1,?_⟩
  refine (equationTrue st (structureOf old.1 m hw) old.2.1.ok).mp (h i m _ ⟨hw,fun t k => ?_⟩)
  refine (termFrees _ _ _ t _ _ fun y c f => updOther (fun e => free ⟨t,k,?_⟩) _ _).trans (hl t k)
  injection e with e q
  exact e ▸ q ▸ f

theorem betaSound {thy : Thy} {t n a} (new : SequentTyped (thy,[]) (h_equation (.Comb (.Abs (.Var n a) t) (.Var n a)) t)) :
    Meant mem (thy,[]) (h_equation (.Comb (.Abs (.Var n a) t) (.Var n a)) t) := fun i m v ⟨hv,_⟩ => by
  have str := structureOf new.1 m hv
  refine (equationTrue st str new.2.1.ok).mpr ?_
  have p := eqParts new.2.1.ok
  have ok := ((Synth.Syntax.term_ok_def.2.2.1 thy.1 _ _).mp p.1).2.1
  have hx : mem (v.2 (n,a)) (typesem i.1 v.1 a) := hv.2 n a ok
  have same : (fun z => termsem mem thy.1.2 i (v.1,update (n,a) z v.2) t) (v.2 (n,a)) = termsem mem thy.1.2 i v t :=
    termFrees _ _ _ t _ _ fun y c _ => by
      by_cases e : (n,a) = (y,c)
      · rw [← e, updSame]
      · exact updOther e _ _
  exact (applyAbstract st hx (termMem st str.2.2.1 str.2.1.1 t _ (valUpdate hv hx) p.2.1)).trans same

theorem deductSound {thy : Thy} {l r c d} (old : SequentTyped (thy,l) c) (old' : SequentTyped (thy,r) d)
    (new : SequentTyped (thy,h_TERM_UNION (h_TERM_REMOVE d l) (h_TERM_REMOVE c r)) (h_equation c d))
    (hc : Meant mem (thy,l) c) (hd : Meant mem (thy,r) d) :
    Meant mem (thy,h_TERM_UNION (h_TERM_REMOVE d l) (h_TERM_REMOVE c r)) (h_equation c d) := fun i m v ⟨hv,hl⟩ => by
  have str := structureOf old.1 m hv
  refine (equationTrue st str new.2.1.ok).mpr ?_
  refine truthEq st (boolSem st str old.2.1) (boolSem st str old'.2.1) ?_
  have hyp {k p} (hk : every (Valid thy.1) k) (hp : Valid thy.1 p) (e : termsem mem thy.1.2 i v p = trueSet mem)
      (side : ∀ t ∈ h_TERM_REMOVE p k, t ∈ h_TERM_REMOVE d l ∨ t ∈ h_TERM_REMOVE c r) :
      every (fun t => termsem mem thy.1.2 i v t = trueSet mem) k := fun t mt => by
    by_cases a : h_ACONV p t
    · exact trueAlpha a (validBound hp) (validBound (hk t mt)) e
    · obtain ⟨u,mu,b⟩ := unionKeeps _ _ t (side t (removeKeeps p k t mt a))
      exact trueAlpha b (validBound (new.2.2 u mu)) (validBound (hk t mt)) (hl u mu)
  exact ⟨fun e => hd i m v ⟨hv,hyp old'.2.2 old.2.1 e fun _ => .inr⟩,
    fun e => hc i m v ⟨hv,hyp old.2.2 old'.2.1 e fun _ => .inl⟩⟩

theorem eqMpSound {thy : Thy} {l r p p' q} (old : SequentTyped (thy,l) (h_equation p q)) (old' : SequentTyped (thy,r) p')
    (a : h_ACONV p p') (hl : Meant mem (thy,l) (h_equation p q)) (hr : Meant mem (thy,r) p') :
    Meant mem (thy,h_TERM_UNION l r) q := fun i m v ⟨hv,h⟩ => by
  have str := structureOf old.1 m hv
  have k := unionTrue old.2.2 old'.2.2 h
  have e := (equationTrue st str old.2.1.ok).mp (hl i m v ⟨hv,k.1⟩)
  have parts := eqParts old.2.1.ok
  exact e.symm.trans ((alphaSem a (boundOf parts.1) (validBound old'.2.1)).trans (hr i m v ⟨hv,k.2⟩))

theorem combSound {thy : Thy} {l r f g x y} (old : SequentTyped (thy,l) (h_equation f g))
    (old' : SequentTyped (thy,r) (h_equation x y))
    (new : SequentTyped (thy,h_TERM_UNION l r) (h_equation (.Comb f x) (.Comb g y)))
    (hl : Meant mem (thy,l) (h_equation f g)) (hr : Meant mem (thy,r) (h_equation x y)) :
    Meant mem (thy,h_TERM_UNION l r) (h_equation (.Comb f x) (.Comb g y)) := fun i m v ⟨hv,h⟩ => by
  have str := structureOf old.1 m hv
  have k := unionTrue old.2.2 old'.2.2 h
  exact (equationTrue st str new.2.1.ok).mpr (applyEq
    ((equationTrue st str old.2.1.ok).mp (hl i m v ⟨hv,k.1⟩))
    ((equationTrue st str old'.2.1.ok).mp (hr i m v ⟨hv,k.2⟩)))

theorem reflSound {thy : Thy} {t} (new : SequentTyped (thy,[]) (h_equation t t)) :
    Meant mem (thy,[]) (h_equation t t) := fun _ m _ ⟨hv,_⟩ =>
  (equationTrue st (structureOf new.1 m hv) new.2.1.ok).mpr rfl

theorem substValuation {s : Sig} {i : Interp U} {v} (hi : IsInterpretation mem s i) (hs : IsStdTypes mem i.1)
    (hv : IsValuation mem s.1 i.1 v) {e : Env} (good : GoodEnv s e) :
    IsValuation mem s.1 i.1 (v.1,substVal mem s.2 i v e) := ⟨hv.1,fun x a ok => by
  change mem (termsem mem s.2 i v (Monadic.Proof.image e (.Var x a))) _
  have k : h_term_ok s (Monadic.Proof.image e (.Var x a)) := by
    rcases revMem (H_term.Var x a) (.Var x a) e with k | k
    · exact (good _ _ k).elim fun _ q => q.elim fun _ q => q.2.2
    · rw [Monadic.Proof.image, k]; exact ok
  have t := termMem st hi hs _ v.2 hv k
  rwa [imageType (envTypes good)] at t⟩

theorem instSound {thy : Thy} {l c} {e : Env} (good : GoodEnv thy.1 e) (old : SequentTyped (thy,l) c)
    (new : SequentTyped (thy,h_TERM_IMAGE (h_VSUBST e) l) (h_VSUBST e c)) (h : Meant mem (thy,l) c) :
    Meant mem (thy,h_TERM_IMAGE (h_VSUBST e) l) (h_VSUBST e c) := fun i m v ⟨hv,hl⟩ => by
  have str := structureOf old.1 m hv
  have env := envTypes good
  have hw := substValuation st str.2.2.1 str.2.1.1 hv good
  refine (substSem _ _ _ c (validBound old.2.1) e env v.2).trans (h i m _ ⟨hw,fun t k => ?_⟩)
  refine (substSem _ _ _ t (validBound (old.2.2 t k)) e env v.2).symm.trans ?_
  exact imageTrue new.2.2 (fun t k => validBound (substValid good t (old.2.2 t k))) hl t k

omit st in
theorem typeSound {thy : Thy} {l c} {e : TySubst} (good : every (h_type_ok thy.1.1) (e.map Prod.fst))
    (old : SequentTyped (thy,l) c) (new : SequentTyped (thy,h_TERM_IMAGE (Synth.h_INST e) l) (Synth.h_INST e c))
    (h : Meant mem (thy,l) c) :
    Meant mem (thy,h_TERM_IMAGE (Synth.h_INST e) l) (Synth.h_INST e c) := fun i m v ⟨hv,hl⟩ => by
  have std := old.1.2.2
  have str := structureOf old.1 m hv
  have g := goodTypes (s := thy.1) good
  have sem (t) (ok : h_term_ok thy.1 t) := coreSem (mem := mem) std g i v.1 t ok [] _ (rootResult std ok g) v.2
  have ok (a) (k : h_type_ok thy.1.1 a) : h_type_ok thy.1.1 (h_TYPE_SUBST e a) :=
    (readTypeOk _ _).mpr (readSubst e a ▸ typeSubstOk g ((readTypeOk _ _).mp k))
  have hw : IsValuation mem thy.1.1 i.1 (instVal i e v) :=
    ⟨fun x => typesemInhabited hv.1 str.2.2.1.1 _ (ok (.Tyvar x) (by rw [Synth.Syntax.type_ok_def.1]; trivial)),
      fun x a k => by
        change mem (v.2 (x,h_TYPE_SUBST e a)) (typesem i.1 (fun x => typesem i.1 v.1 _) a)
        rw [← typesemSubst]
        exact hv.2 x _ (ok a k)⟩
  refine (sem c old.2.1.ok).trans (h i m _ ⟨hw,fun t k => ?_⟩)
  refine (sem t (old.2.2 t k).ok).symm.trans (imageTrue new.2.2 (fun t k => ?_) hl t k)
  exact validBound (instValid std good t (old.2.2 t k))

omit st in
theorem entailsOf {j c} (t : SequentTyped j c) (o : Ordered j.2) (m : Meant mem j c) : Entails mem j c :=
  have all : every (Valid j.1.1) (c::j.2) := fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ t.2.1) (t.2.2 _)
  ⟨t.1,fun x m => (all x m).ok,fun x m => (all x m).bool,orderedSorted o,m⟩

/-- Every sequent derivable in the HOL proof system is valid. -/
theorem provesSound {j c} (h : h_proves j c) : Entails mem j c := by
  have rules := Synth.Syntax.proves_rules
  have sem : h_proves j c ∧ Meant mem j c := h (fun j c => h_proves j c ∧ Meant mem j c)
    ⟨fun l x y thy a n k =>
       have new := rules.1 l x y thy a n ⟨k.1,k.2.1,k.2.2.1⟩
       ⟨new,absSound st k.1 (sequentTyped k.2.2.1) (sequentTyped new) k.2.2.2⟩,
     fun p thy k => ⟨rules.2.1 p thy k,fun _ _ _ hv => hv.2 p List.mem_cons_self⟩,
     fun t thy a n k =>
       have new := rules.2.2.1 t thy a n k
       ⟨new,betaSound st (sequentTyped new)⟩,
     fun c d l r thy k =>
       have new := rules.2.2.2.1 c d l r thy ⟨k.1.1,k.2.1⟩
       ⟨new,deductSound st (sequentTyped k.1.1) (sequentTyped k.2.1) (sequentTyped new) k.1.2 k.2.2⟩,
     fun l r p p' q thy k =>
       ⟨rules.2.2.2.2.1 l r p p' q thy ⟨k.1.1,k.2.1.1,k.2.2⟩,
         eqMpSound st (sequentTyped k.1.1) (sequentTyped k.2.1.1) k.2.2 k.1.2 k.2.1.2⟩,
     fun c l e thy k =>
       have new := rules.2.2.2.2.2.1 c l e thy ⟨k.1,k.2.1⟩
       ⟨new,instSound st (fun s s' m => k.1 s s' m) (sequentTyped k.2.1) (sequentTyped new) k.2.2⟩,
     fun c l thy e k =>
       have new := rules.2.2.2.2.2.2.1 c l thy e ⟨k.1,k.2.1⟩
       ⟨new,typeSound k.1 (sequentTyped k.2.1) (sequentTyped new) k.2.2⟩,
     fun l r f x g y thy k =>
       have new := rules.2.2.2.2.2.2.2.1 l r f x g y thy ⟨k.1.1,k.2.1.1,k.2.2⟩
       ⟨new,combSound st (sequentTyped k.1.1) (sequentTyped k.2.1.1) (sequentTyped new) k.1.2 k.2.1.2⟩,
     fun t thy k =>
       have new := rules.2.2.2.2.2.2.2.2.1 t thy k
       ⟨new,reflSound st (sequentTyped new)⟩,
     fun p thy k => ⟨rules.2.2.2.2.2.2.2.2.2 p thy k,fun _ m => m.2.2 p k.2⟩⟩
  exact entailsOf (sequentTyped h) (orderedProof h) sem.2

end
end Hol2Lean.Candle.Semantics
