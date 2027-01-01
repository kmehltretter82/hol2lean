import Hol2Lean.Candle.Semantics.Model
import Hol2Lean.Candle.Monadic.Proof.TypeInst

/- The meaning of a term depends only on its free variables, respects alpha
   equivalence and commutes with substitution and type instantiation. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Standard hiding image
open Monadic hiding h_tyvars
open Synth (H_type H_term h_typeof h_TYPE_SUBST h_tyvars h_tvars h_term_ok h_has_type h_is_std_sig
  h_type_ok h_VFREE_IN h_VSUBST h_INST_CORE h_RACONV h_ACONV h_equation)

variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

theorem updSame {α β} (p : α) (m : β) (f) : update p m f p = m := ite_eq_left rfl
theorem updOther {α β} {p q : α} (h : p ≠ q) (m : β) (f) : update p m f q = f q := ite_eq_right h

theorem applyEq {f g x y : U} (hf : f = g) (hx : x = y) : apply mem f x = apply mem g y := by rw [hf, hx]

theorem boundOf {s : Sig} : ∀ {t}, h_term_ok s t → Bound t
  | .Var .., _ | .Const .., _ => trivial
  | .Comb f x, h => have k := (Synth.Syntax.term_ok_def.2.2.1 s f x).mp h; ⟨boundOf k.1,boundOf k.2.1⟩
  | .Abs v b, h =>
    have ⟨n,a,e,_,k⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp h
    ⟨⟨n,a,e⟩,boundOf k⟩

/-- Only the values of the free variables matter. -/
theorem termFrees (s : FMap MLString H_type) (i : Interp U) (τ) : ∀ t (σ σ' : TmVal U),
    (∀ x a, h_VFREE_IN (.Var x a) t → σ (x,a) = σ' (x,a)) → termsem mem s i (τ,σ) t = termsem mem s i (τ,σ') t
  | .Var x a, _, _, h => h x a rfl
  | .Const .., _, _, _ => rfl
  | .Comb f x, σ, σ', h => applyEq (termFrees s i τ f σ σ' fun x a k => h x a (.inl k))
      (termFrees s i τ x σ σ' fun x a k => h x a (.inr k))
  | .Abs (.Var x a) b, σ, σ', h => congrArg (abstract mem _ _) <| funext fun m =>
      termFrees s i τ b _ _ fun y c f => by
        by_cases e : (x,a) = (y,c)
        · rw [e, updSame, updSame]
        · rw [updOther e, updOther e]
          exact h y c ⟨fun k => e (by injection k with k l; rw [k, l]),f⟩
  | .Abs (.Const ..) _, _, _, _ | .Abs (.Comb ..) _, _, _, _ | .Abs (.Abs ..) _, _, _, _ => rfl

/- Typing. -/

theorem typeOk {s : Sig} {t} (std : h_is_std_sig s) (h : h_term_ok s t) : h_type_ok s.1 (h_typeof t) :=
  (readTypeOk _ _).mpr (readTypeof t ▸ (((readOk s t).mp h).inspect (readStd std)).2)

theorem readTypeInj {a b : H_type} (h : readType a = readType b) : a = b :=
  (writeRead a).symm.trans ((congrArg writeType h).trans (writeRead b))

theorem combTypes {s : Sig} {f x} (h : h_term_ok s (.Comb f x)) : ∃ a b, h_typeof f = h_mk_fun_ty a b ∧
    h_typeof x = a ∧ h_typeof (.Comb f x) = b := by
  obtain ⟨b,ty⟩ := ((Synth.Syntax.term_ok_def.2.2.1 s f x).mp h).2.2
  have ty := readHas ty
  cases ty with
  | @comb _ _ a _ hf hx =>
    have hf := (inspectType hf).1
    have hx := (inspectType hx).1
    rw [← readTypeof] at hf hx
    have e : h_typeof f = h_mk_fun_ty (writeType a) b := readTypeInj (hf.trans (by
      change _ = HolType.tyapp _ [readType (writeType a),readType b]
      rw [readWrite]; rfl))
    refine ⟨_,b,e,?_,?_⟩
    · have := congrArg writeType hx
      rwa [writeRead] at this
    · rw [Synth.Syntax.typeof_def.2.2.1, e]; rfl

omit [Nonempty U] in
theorem valUpdate {ts : FMap MLString Nat} {δ : TyAss U} {τ σ x a m} (h : IsValuation mem ts δ (τ,σ))
    (hm : mem m (typesem δ τ a)) : IsValuation mem ts δ (τ,update (x,a) m σ) :=
  ⟨h.1,fun y c ok => by
    change mem (update (x,a) m σ (y,c)) _
    by_cases e : (x,a) = (y,c)
    · rw [← e, updSame]; injection e with _ e; exact e ▸ hm
    · rw [updOther e]; exact h.2 y c ok⟩

/-- The value of a constant at an instance of its declared type. -/
theorem constMem (st : IsSetTheory mem) {s : Sig} {i : Interp U} {τ : TyVal U} {n a}
    (hi : IsInterpretation mem s i) (hτ : IsTypeValuation mem τ) (ok : h_term_ok s (.Const n a)) :
    mem (instanceOf s.2 i n a τ) (typesem i.1 τ a) := by
  classical
  obtain ⟨b,hb,ha,j,rfl⟩ := (Synth.Syntax.term_ok_def.2.1 s n a).mp ok
  rw [instanceEq hb, typesemSubst]
  let ρ : TyVal U := fun v => if v ∈ h_tyvars b then typesem i.1 τ (h_TYPE_SUBST j (.Tyvar v)) else two mem
  have on (v) (m : v ∈ h_tyvars b) : ρ v = typesem i.1 τ (h_TYPE_SUBST j (.Tyvar v)) := ite_eq_left m
  have args : ∀ b, h_type_ok s.1 (h_TYPE_SUBST j b) → ∀ v ∈ h_tyvars b, h_type_ok s.1 (h_TYPE_SUBST j (.Tyvar v)) :=
    Synth.type_induct (fun n ok v m => by
      rw [Synth.Syntax.tyvars_def.1] at m
      exact List.mem_singleton.mp m ▸ ok) fun n l ih ok v m => by
      rw [Synth.Syntax.TYPE_SUBST_def.2] at ok
      replace ok := (Eq.mp (Synth.Syntax.type_ok_def.2 _ _ _) ok).2
      rw [Synth.Syntax.tyvars_def.2] at m
      clear n
      induction l with
      | nil => exact nomatch m
      | cons a l more =>
        exact ((memUnion v _ _).mp m).elim (ih a List.mem_cons_self (ok _ List.mem_cons_self) v)
          fun k => more (fun b k => ih b (.tail _ k)) k fun x k => ok x (.tail _ k)
  have hρ : IsTypeValuation mem ρ := fun v => by
    by_cases m : v ∈ h_tyvars b
    · rw [on v m]; exact typesemInhabited hτ hi.1 _ (args b ha v m)
    · exact ⟨_,(congrArg (mem (trueSet mem)) (ite_eq_right m)).mpr ((memBoolset st).mpr (.inl rfl))⟩
  have h := hi.2 n b ((flookup_eq _ _ _).mp hb) ρ hρ
  rw [typesemVars b on, List.map_congr_left fun v m => on v ((memSorted b v).mp m)] at h
  exact h

/-- A term denotes an element of its type. -/
theorem termMem (st : IsSetTheory mem) {s : Sig} {i : Interp U} (hi : IsInterpretation mem s i)
    (hs : IsStdTypes mem i.1) {τ} : ∀ t σ, IsValuation mem s.1 i.1 (τ,σ) → h_term_ok s t →
      mem (termsem mem s.2 i (τ,σ) t) (typesem i.1 τ (h_typeof t))
  | .Var x a, _, v, ok => v.2 x a ok
  | .Const _ _, _, v, ok => constMem st hi v.1 ok
  | .Comb f x, σ, v, ok => by
    obtain ⟨a,b,ef,ex,e⟩ := combTypes ok
    have k := (Synth.Syntax.term_ok_def.2.2.1 s f x).mp ok
    have hf := termMem st hi hs f σ v k.1
    have hx := termMem st hi hs x σ v k.2.1
    rw [ef, typesemFun hs] at hf
    rw [e]
    exact applyMem st (ex ▸ hx) hf
  | .Abs v b, σ, k, ok => by
    obtain ⟨x,a,rfl,_,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp ok
    refine Eq.mpr (congrArg (mem _) (typesemFun hs τ a (h_typeof b))) ?_
    exact abstractMem st fun m hm => termMem st hi hs b _ (valUpdate k hm) hb

/- Equations. -/

theorem structureOf {thy : Monadic.Proof.Thy} {i : Interp U} {v} (ok : Synth.h_theory_ok thy) (m : Models mem i thy)
    (hv : IsValuation mem thy.1.1 i.1 v) : IsStructure mem thy.1 i v := ⟨ok.2.2,m.2.1,m.1,hv⟩

theorem eqVars : sortedVars (eqTy (.Tyvar (lit "A"))) = [lit "A"] := by
  have e : h_tyvars (eqTy (.Tyvar (lit "A"))) = [lit "A"] := by
    rw [eqTy, h_mk_fun_ty, h_mk_fun_ty, h_bool_ty]
    simp [Synth.Syntax.tyvars_def.1 _, Synth.Syntax.tyvars_def.2 _ _, listUnion, listInsert]
  rw [sortedVars, e]
  rfl

theorem equalSem {s : Sig} {i : Interp U} {v a} (h : IsStructure mem s i v) (ok : h_type_ok s.1 a) :
    termsem mem s.2 i v (equals a) = equality mem [typesem i.1 v.1 a] := by
  have look : flookup s.2 (lit "=") = some (eqTy (.Tyvar (lit "A"))) := h.1.2.2
  have inst : h_TYPE_SUBST [(a,.Tyvar (lit "A"))] (eqTy (.Tyvar (lit "A"))) = eqTy a := (eqInstance a).symm
  change instanceOf s.2 i (lit "=") (eqTy a) v.1 = _
  rw [← inst, instanceEq look, eqVars]
  let ρ : TyVal U := fun w => typesem i.1 v.1 (h_TYPE_SUBST [(a,.Tyvar (lit "A"))] (.Tyvar w))
  have here : h_TYPE_SUBST [(a,.Tyvar (lit "A"))] (.Tyvar (lit "A")) = a := by
    rw [Synth.Syntax.TYPE_SUBST_def.1]; exact ite_eq_left rfl
  have hρ : IsTypeValuation mem ρ := fun w => by
    by_cases e : w = lit "A"
    · subst e
      change inhabited mem (typesem _ _ _)
      rw [here]
      exact typesemInhabited h.2.2.2.1 h.2.2.1.1 _ ok
    · change inhabited mem (typesem _ _ _)
      rw [Synth.Syntax.TYPE_SUBST_def.1]
      have miss : revAssocd (H_type.Tyvar w) [(a,H_type.Tyvar (lit "A"))] (.Tyvar w) = .Tyvar w :=
        ite_eq_right fun k => e (H_type.Tyvar.inj k).symm
      rw [miss, typesem]
      exact h.2.2.2.1 w
  refine (h.2.1.2 ρ hρ).trans ?_
  change equality mem [typesem i.1 v.1 _] = _
  rw [here]

theorem eqParts {s : Sig} {x y} (h : h_term_ok s (h_equation x y)) :
    h_term_ok s x ∧ h_term_ok s y ∧ h_typeof x = h_typeof y := by
  have k := (Synth.Syntax.term_ok_def.2.2.1 s _ y).mp h
  have hx := (Synth.Syntax.term_ok_def.2.2.1 s _ x).mp k.1
  obtain ⟨a,b,ef,ex,_⟩ := combTypes h
  refine ⟨hx.2.1,k.2.1,?_⟩
  have e : h_mk_fun_ty (h_typeof x) h_bool_ty = h_mk_fun_ty a b := ef
  have := (H_type.Tyapp.inj e).2
  exact (List.cons.inj this).1.trans ex.symm

/-- An equation is true exactly when both sides have the same meaning. -/
theorem equationSem (st : IsSetTheory mem) {s : Sig} {i : Interp U} {v x y} (h : IsStructure mem s i v)
    (ok : h_term_ok s (h_equation x y)) : termsem mem s.2 i v (h_equation x y) =
      boolean mem (termsem mem s.2 i v x = termsem mem s.2 i v y) := by
  have p := eqParts ok
  have hx := termMem st h.2.2.1 h.2.1.1 x v.2 h.2.2.2 p.1
  have hy := termMem st h.2.2.1 h.2.1.1 y v.2 h.2.2.2 p.2.1
  change apply mem (apply mem (termsem mem s.2 i v (equals (h_typeof x))) _) _ = _
  rw [equalSem h (typeOk h.1 p.1), equality, hd]
  rw [applyAbstract st hx (abstractMem st fun _ _ => booleanMem st _)]
  exact applyAbstract st (p.2.2 ▸ hy) (booleanMem st _)

theorem equationTrue (st : IsSetTheory mem) {s : Sig} {i : Interp U} {v x y} (h : IsStructure mem s i v)
    (ok : h_term_ok s (h_equation x y)) : termsem mem s.2 i v (h_equation x y) = trueSet mem ↔
      termsem mem s.2 i v x = termsem mem s.2 i v y := by
  rw [equationSem st h ok]; exact booleanTrue st

/- Alpha equivalence. -/

private def Linked (e : Env) := ∀ p ∈ e, h_typeof p.1 = h_typeof p.2

private theorem linkedVars : ∀ {e : Env} {x y}, alphaPair e (x,y) → Linked e → h_typeof x = h_typeof y
  | [], _, _, h, _ => congrArg h_typeof h
  | _::_, x, y, h, l => h.elim (fun e => l (x,y) (e.symm ▸ List.mem_cons_self))
      fun h => linkedVars h.2.2 fun p m => l p (.tail _ m)

theorem alphaSem {s : FMap MLString H_type} {i : Interp U} {v x y} (h : h_ACONV x y) (hx : Bound x) (hy : Bound y) :
    termsem mem s i v x = termsem mem s i v y :=
  (h (fun e p => Bound p.1 → Bound p.2 → Linked e → h_typeof p.1 = h_typeof p.2 ∧
      ∀ τ (σ σ' : TmVal U), (∀ x a y b, alphaPair e (.Var x a,.Var y b) → σ (x,a) = σ' (y,b)) →
        termsem mem s i (τ,σ) p.1 = termsem mem s i (τ,σ') p.2)
    ⟨fun _ _ _ _ _ k _ _ l => ⟨linkedVars k l,fun _ _ _ h => h _ _ _ _ k⟩,
     fun _ _ _ _ _ _ => ⟨rfl,fun _ _ _ _ => rfl⟩,
     fun _ _ _ _ _ k bx by' l =>
       have p := k.1 bx.1 by'.1 l
       have q := k.2 bx.2 by'.2 l
       ⟨congrArg Synth.h_codomain p.1,fun τ σ σ' h => applyEq (p.2 τ σ σ' h) (q.2 τ σ σ' h)⟩,
     fun e x y v w k bx by' l => by
       obtain ⟨⟨n,a,rfl⟩,bx⟩ := bx
       obtain ⟨⟨m,b,rfl⟩,by'⟩ := by'
       have same : a = b := k.1
       subst same
       have p := k.2 bx by' fun p m => (List.mem_cons.mp m).elim (fun e => e ▸ k.1) (l p)
       refine ⟨congrArg (h_mk_fun_ty a) p.1,fun τ σ σ' h => ?_⟩
       change abstract mem _ _ _ = abstract mem _ _ _
       rw [p.1]
       refine congrArg _ (funext fun z => p.2 τ _ _ fun x c y d q => ?_)
       rcases q with q | ⟨nx,ny,q⟩
       · injection q with q r
         injection q with q q'
         injection r with r r'
         subst q q' r r'
         rw [updSame, updSame]
       · rw [updOther fun e => nx (by injection e with e f; rw [e, f]),
           updOther fun e => ny (by injection e with e f; rw [e, f])]
         exact h _ _ _ _ q⟩ hx hy (fun _ m => nomatch m)).2 v.1 v.2 v.2
    fun x a y b e => by
      have e : H_term.Var x a = .Var y b := e
      injection e with e f
      rw [e, f]

/- Substitution. -/

def TypedEnv (e : Env) := ∀ u v, (u,v) ∈ e → ∃ x a, v = H_term.Var x a ∧ h_typeof u = a

theorem imageType {e : Env} (h : TypedEnv e) (x a) : h_typeof (image e (.Var x a)) = a := by
  rcases revMem (H_term.Var x a) (.Var x a) e with m | k
  · obtain ⟨y,b,k,t⟩ := h _ _ m
    exact t.trans (H_term.Var.inj k).2.symm
  · rw [image, k]; rfl

theorem TypedEnv.drop {e : Env} (h : TypedEnv e) (v) : TypedEnv (dropVar v e) :=
  fun _ _ m => h _ _ (inFilter.mp m).1
theorem TypedEnv.push {e : Env} (h : TypedEnv e) (x y a) : TypedEnv ((.Var y a,.Var x a)::e) :=
  fun u v m => (List.mem_cons.mp m).elim (fun k => by injection k with k l; exact ⟨x,a,l,k ▸ rfl⟩) (h u v)

theorem substTypeof : ∀ t, Bound t → ∀ e, TypedEnv e → h_typeof (h_VSUBST e t) = h_typeof t
  | .Var x a, _, e, h => imageType h x a
  | .Const .., _, _, _ => rfl
  | .Comb f x, k, e, h => congrArg Synth.h_codomain (substTypeof f k.1 e h)
  | .Abs _ b, ⟨⟨n,a,rfl⟩,k⟩, e, h => by
    rcases underAbs e n a b with ⟨_,q⟩ | ⟨m,_,q⟩ <;> rw [q]
    · exact congrArg (h_mk_fun_ty a) (substTypeof b k _ (h.drop _))
    · exact congrArg (h_mk_fun_ty a) (substTypeof b k _ ((h.drop _).push n m a))

/-- The values of the variables after substituting. -/
noncomputable def substVal (mem : U → U → Prop) (s : FMap MLString H_type) (i : Interp U) (v : Valuation U) (e : Env) :
    TmVal U := fun p => termsem mem s i v (image e (.Var p.1 p.2))

theorem substSem (s : FMap MLString H_type) (i : Interp U) (τ) : ∀ t, Bound t → ∀ e, TypedEnv e → ∀ σ,
    termsem mem s i (τ,σ) (h_VSUBST e t) = termsem mem s i (τ,substVal mem s i (τ,σ) e) t
  | .Var .., _, _, _, _ => rfl
  | .Const .., _, _, _, _ => rfl
  | .Comb f x, k, e, h, σ => applyEq (substSem s i τ f k.1 e h σ) (substSem s i τ x k.2 e h σ)
  | .Abs _ b, ⟨⟨n,a,rfl⟩,k⟩, e, h, σ => by
    -- The new binder z must not be free in the image of any other variable.
    have body (z : MLString) (j : Env) (hj : TypedEnv j) (hit : image j (.Var n a) = .Var z a)
        (miss : ∀ y c, H_term.Var y c ≠ .Var n a → image j (.Var y c) = image e (.Var y c))
        (fresh : ∀ y c, H_term.Var y c ≠ .Var n a → h_VFREE_IN (.Var y c) b →
          ¬h_VFREE_IN (.Var z a) (image e (.Var y c))) :
        termsem mem s i (τ,σ) (.Abs (.Var z a) (h_VSUBST j b)) =
          termsem mem s i (τ,substVal mem s i (τ,σ) e) (.Abs (.Var n a) b) := by
      change abstract mem _ (typesem i.1 τ (h_typeof (h_VSUBST j b))) _ = abstract mem _ _ _
      rw [substTypeof b k j hj]
      refine congrArg _ (funext fun m => ?_)
      change termsem mem s i (τ,update (z,a) m σ) (h_VSUBST j b) = termsem mem s i (τ,update (n,a) m _) b
      rw [substSem s i τ b k j hj]
      refine termFrees s i τ b _ _ fun y c f => ?_
      by_cases same : H_term.Var y c = .Var n a
      · injection same with p q
        subst p q
        rw [updSame]
        change termsem mem s i _ (image j _) = m
        rw [hit]
        exact updSame _ _ _
      · rw [updOther fun e => same (by injection e with e f; rw [e, f])]
        change termsem mem s i _ (image j _) = termsem mem s i _ (image e _)
        rw [miss y c same]
        refine termFrees s i τ _ _ _ fun w d g => updOther (fun e => ?_) _ _
        injection e with p q
        subst p q
        exact fresh y c same f g
    rcases underAbs e n a b with ⟨safe,q⟩ | ⟨z,⟨_,_,fresh⟩,q⟩ <;> rw [q]
    · refine body n _ (h.drop _) (dropSelf _ _ e) (fun y c ne => dropOther ne _ e) fun y c ne f g => ?_
      rcases revMem (H_term.Var y c) (.Var y c) e with m | k
      · exact safe ⟨_,inFilter.mpr ⟨m,ne⟩,g,f⟩
      · rw [image, k] at g
        exact ne g
    · refine body z _ ((h.drop _).push n z a) (ite_eq_left rfl)
        (fun y c ne => (ite_eq_right (Ne.symm ne)).trans (dropOther ne _ e)) fun y c ne f g => ?_
      refine fresh ((freeSubst z a b k _).mpr ⟨y,c,f,?_⟩)
      rw [image, dropOther ne]
      exact g

/- Type instantiation. -/

theorem typeCompose (i j : TySubst) : ∃ k : TySubst, ∀ a, h_TYPE_SUBST i (h_TYPE_SUBST j a) = h_TYPE_SUBST k a := by
  refine ⟨j.map (fun p => (h_TYPE_SUBST i p.1,p.2)) ++ i,Synth.type_induct (fun n => ?_) fun n l ih => ?_⟩
  · rw [Synth.Syntax.TYPE_SUBST_def.1, Synth.Syntax.TYPE_SUBST_def.1]
    induction j with
    | nil => exact Synth.Syntax.TYPE_SUBST_def.1 n i
    | cons p j ih =>
      by_cases e : p.2 = H_type.Tyvar n
      · simp [revAssocd, e]
      · simpa [revAssocd, e] using ih
  · rw [Synth.Syntax.TYPE_SUBST_def.2, Synth.Syntax.TYPE_SUBST_def.2, Synth.Syntax.TYPE_SUBST_def.2, List.map_map]
    exact congrArg _ (List.map_congr_left ih)

/-- The values of the type and term variables after instantiating types. -/
noncomputable def instVal (i : Interp U) (k : TySubst) (v : Valuation U) : Valuation U :=
  (fun x => typesem i.1 v.1 (h_TYPE_SUBST k (.Tyvar x)),fun p => v.2 (p.1,h_TYPE_SUBST k p.2))

theorem constInst {s : Sig} {i : Interp U} {τ : TyVal U} {n a} (ok : h_term_ok s (.Const n a)) (k : TySubst) :
    instanceOf s.2 i n (h_TYPE_SUBST k a) τ =
      instanceOf s.2 i n a fun x => typesem i.1 τ (h_TYPE_SUBST k (.Tyvar x)) := by
  obtain ⟨b,hb,_,j,rfl⟩ := (Synth.Syntax.term_ok_def.2.1 s n a).mp ok
  obtain ⟨l,hl⟩ := typeCompose k j
  rw [hl, instanceEq hb, instanceEq hb]
  exact congrArg _ (List.map_congr_left fun v _ => by rw [← hl, typesemSubst k])

theorem coreSem {s : Sig} (std : h_is_std_sig s) {k : TySubst} (good : GoodTypes (readSig s).1 (pairs readType k))
    (i : Interp U) (τ) : ∀ t, h_term_ok s t → ∀ e u, h_INST_CORE e k t = .result u → ∀ σ,
      termsem mem s.2 i (τ,σ) u = termsem mem s.2 i (instVal i k (τ,σ)) t
  | .Var n a, _, e, u, run, σ => by
    rw [Synth.Syntax.INST_CORE_def.1] at run
    by_cases h : revAssocd (H_term.Var n (h_TYPE_SUBST k a)) e (.Var n a) = .Var n a
    · have run := (pick h).symm.trans run
      injection run with run
      exact run ▸ rfl
    · exact nomatch (skip h).symm.trans run
  | .Const n a, ok, e, u, run, σ => by
    rw [Synth.Syntax.INST_CORE_def.2.1] at run
    injection run with run
    exact run ▸ constInst ok k
  | .Comb f x, ok, e, u, run, σ => by
    have p := (Synth.Syntax.term_ok_def.2.2.1 s f x).mp ok
    rw [Synth.Syntax.INST_CORE_def.2.2.1] at run
    cases hf : h_INST_CORE e k f with
    | clash w => rw [hf] at run; exact nomatch (pick (p := isClash (Result.clash w)) trivial).symm.trans run
    | result g =>
      cases hx : h_INST_CORE e k x with
      | clash w =>
        rw [hf, hx] at run
        exact nomatch ((skip (p := isClash (Result.result g)) id).trans
          (pick (p := isClash (Result.clash w)) trivial)).symm.trans run
      | result y =>
        rw [hf, hx] at run
        have run := ((skip (p := isClash (Result.result g)) id).trans
          (skip (p := isClash (Result.result y)) id)).symm.trans run
        injection run with run
        subst run
        exact applyEq (coreSem std good i τ f p.1 e g hf σ)
          (coreSem std good i τ x p.2.1 e y hx σ)
  | .Abs v b, ok, e, u, run, σ => by
    obtain ⟨n,a,rfl,ha,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp ok
    -- Any successful body gives the result, provided its binder is fresh.
    have body (z : MLString) (w : H_term) (ty : h_typeof w = h_TYPE_SUBST k (h_typeof b))
        (same : ∀ m, termsem mem s.2 i (τ,update (z,h_TYPE_SUBST k a) m σ) w =
          termsem mem s.2 i (τ |> fun _ => (instVal i k (τ,σ)).1,update (n,a) m (instVal i k (τ,σ)).2) b) :
        termsem mem s.2 i (τ,σ) (.Abs (.Var z (h_TYPE_SUBST k a)) w) =
          termsem mem s.2 i (instVal i k (τ,σ)) (.Abs (.Var n a) b) := by
      change abstract mem (typesem i.1 τ (h_TYPE_SUBST k a)) (typesem i.1 τ (h_typeof w)) _ = abstract mem _ _ _
      rw [ty, typesemSubst k, typesemSubst k]
      exact congrArg _ (funext same)
    rw [coreAbs] at run
    cases first : h_INST_CORE ((.Var n a,.Var n (h_TYPE_SUBST k a))::e) k b with
    | result w =>
      rw [first] at run
      have run := (pick (p := isResult (Result.result w)) trivial).symm.trans run
      injection run with run
      subst run
      have facts := instFacts std hb good first
      refine body n w facts.1 fun m => (coreSem std good i τ b hb _ w first _).trans ?_
      refine termFrees s.2 i _ b _ _ fun y c f => ?_
      by_cases same : (n,a) = (y,c)
      · rw [← same, updSame]; exact updSame _ _ _
      · rw [updOther same]
        refine updOther (fun q => ?_) _ _
        have q : H_term.Var n (h_TYPE_SUBST k a) = .Var y (h_TYPE_SUBST k c) := by
          injection q with q r; exact congr (congrArg _ q) r
        have hit : revAssocd (H_term.Var y (h_TYPE_SUBST k c)) ((.Var n a,.Var n (h_TYPE_SUBST k a))::e) (.Var y c) =
            .Var n a := ite_eq_left q
        have r := hit.symm.trans (facts.2 y c f).1
        injection r with r r'
        exact same (by rw [r, r'])
    | clash w =>
      rw [first] at run
      have run := (skip (p := isResult (Result.clash w)) id).symm.trans run
      by_cases cl : w = .Var n (h_TYPE_SUBST k a)
      · have run := (skip (not_not_intro cl)).symm.trans run
        let z := Synth.h_VARIANT (h_INST_CORE [] k b).value n.bytes (h_TYPE_SUBST k a)
        have rn : TypedEnv [(.Var z a,.Var n a)] := TypedEnv.push (e := []) (fun _ _ m => absurd m List.not_mem_nil) n z a
        have bb : Bound b := boundOf hb
        have hb' : h_term_ok s (h_VSUBST [(.Var z a,.Var n a)] b) := renameOk std ha hb n z
        cases second : h_INST_CORE ((.Var z a,.Var z (h_TYPE_SUBST k a))::e) k (h_VSUBST [(.Var z a,.Var n a)] b) with
        | clash w' =>
          rw [second] at run
          exact nomatch (skip (p := isResult (Result.clash w')) id).symm.trans run
        | result w' =>
          rw [second] at run
          have run := (pick (p := isResult (Result.result w')) trivial).symm.trans run
          injection run with run
          subst run
          have facts := instFacts std hb' good second
          have root := (instFacts std hb good (rootResult std hb good)).2
          have fresh : ¬h_VFREE_IN (.Var z (h_TYPE_SUBST k a)) (Synth.h_INST k b) := (Synth.firstFresh _ _ _).1
          refine body z w' (facts.1.trans (congrArg _ (substTypeof b bb _ rn))) fun m => ?_
          refine (coreSem std good i τ _ hb' _ w' second _).trans ((substSem s.2 i _ b bb _ rn _).trans ?_)
          refine termFrees s.2 i _ b _ _ fun y c f => ?_
          by_cases same : H_term.Var n a = .Var y c
          · injection same with p q
            subst p q
            rw [updSame]
            change termsem mem s.2 i _ (Monadic.Proof.image _ _) = m
            rw [show Monadic.Proof.image [(H_term.Var z a,H_term.Var n a)] (.Var n a) = .Var z a from ite_eq_left rfl]
            exact updSame _ _ _
          · rw [updOther fun e => same (by injection e with e f; rw [e, f])]
            change termsem mem s.2 i _ (Monadic.Proof.image _ _) = _
            rw [show Monadic.Proof.image [(H_term.Var z a,H_term.Var n a)] (.Var y c) = .Var y c from ite_eq_right same]
            refine updOther (fun e => fresh ?_) _ _
            have e : H_term.Var z (h_TYPE_SUBST k a) = .Var y (h_TYPE_SUBST k c) := by
              injection e with e f; exact congr (congrArg _ e) f
            exact e ▸ (root y c f).2
      · have run := (pick cl).symm.trans run
        exact nomatch run
termination_by t => Synth.h_sizeof t
decreasing_by all_goals simp only [Synth.h_sizeof, Synth.renameSize, Synth.add_eq, id, bit1, bit2] <;> omega

end Hol2Lean.Candle.Semantics
