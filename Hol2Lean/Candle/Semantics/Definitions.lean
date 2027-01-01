import Hol2Lean.Candle.Semantics.Extension

/- Constant specifications and type definitions have models. The new constants
   denote their witnesses. The new type denotes the elements that satisfy its
   predicate. This follows holExtensionScript.sml. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof
open Monadic.Proof renaming sigOf → sigIn
open Standard hiding image
open Monadic hiding h_tyvars
open Synth (H_type H_term H_update h_typeof h_TYPE_SUBST h_tyvars h_tvars h_term_ok h_type_ok
  h_VFREE_IN h_VSUBST h_equation h_updates h_proves h_CLOSED h_consts_of_upd h_axexts_of_upd h_conexts_of_upd)

variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

/-- A declared constant at its declared type. -/
theorem declaredSem {s : Sig} {i : Interp U} {n b} (h : s.2.val n b) (v) :
    termsem mem s.2 i v (.Const n b) = i.2 n ((sortedVars b).map v.1) := by
  have e := instanceEq (i := i) (j := []) ((flookup_eq _ _ _).mpr h) v.1
  rw [nilType] at e
  exact e.trans (congrArg _ (List.map_congr_left fun x _ => by rw [nilType, typesem]))

theorem closedSem {s : FMap MLString H_type} {i : Interp U} {t} (h : h_CLOSED t) (τ σ σ') :
    termsem mem s i (τ,σ) t = termsem mem s i (τ,σ') t :=
  termFrees s i τ t σ σ' fun x a f => absurd f (h x a)

/- Specifications. -/

omit [Nonempty U] in
private theorem specAt (f : H_term → List U → U) (γ : TmAss U) : ∀ {ws : WitnessList}, (ws.map Prod.fst).Nodup →
    ∀ q ∈ ws, ws.foldr (fun q γ => update q.1 (f q.2) γ) γ q.1 = f q.2
  | [], _, _, m => nomatch m
  | w::ws, nd, q, m => by
    rw [List.foldr_cons]
    have nd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | m
    · exact updSame _ _ _
    · rw [updOther fun e => nd.1 (List.mem_map.mpr ⟨q,m,e.symm⟩)]
      exact specAt f γ nd.2 q m

omit [Nonempty U] in
private theorem specOther (f : H_term → List U → U) (γ : TmAss U) {n} : ∀ {ws : WitnessList}, n ∉ ws.map Prod.fst →
    ws.foldr (fun q γ => update q.1 (f q.2) γ) γ n = γ n
  | [], _ => rfl
  | w::ws, h => by
    exact (updOther (by intro e; subst e; exact h List.mem_cons_self) _ _).trans
      (specOther f γ fun m => h (.tail _ m))

private theorem imageRepl (d : H_term) : ∀ {ws : WitnessList}, ∀ q ∈ ws,
    revAssocd (H_term.Var q.1 (h_typeof q.2)) (ws.map repl) d = .Const q.1 (h_typeof q.2)
  | w::ws, q, m => by
    by_cases e : H_term.Var w.1 (h_typeof w.2) = .Var q.1 (h_typeof q.2)
    · refine (ite_eq_left e).trans ?_
      injection e with e f
      rw [repl, e, f]
    · exact (ite_eq_right e).trans (imageRepl d q ((List.mem_cons.mp m).resolve_left fun k => e (k ▸ rfl)))

theorem specificationSound (st : IsSetTheory mem) {c ws p} (ok : TheoryValid c)
    (step : h_updates (.ConstSpec ws p) c) (proof : h_proves (theoryOf c,ws.map witness) p)
    (closed : ∀ q ∈ ws, h_CLOSED q.2 ∧ ∀ x, x ∈ h_tvars q.2 → x ∈ h_tyvars (h_typeof q.2))
    (fresh : ∀ q ∈ ws, ¬fdom (sigIn c).2 q.1) (nd : (ws.map Prod.fst).Nodup) :
    SoundUpdate mem c (.ConstSpec ws p) := fun i m => by
  have std := ok.2.2
  have wf := sequentTyped proof
  have hyp (q) (k : q ∈ ws) : Valid (sigIn c) (witness q) := wf.2.2 _ (List.mem_map.mpr ⟨q,k,rfl⟩)
  have term (q) (k : q ∈ ws) : h_term_ok (sigIn c) q.2 := (eqParts (hyp q k).ok).2.1
  -- The value of a constant is the value of its witness.
  let value (t : H_term) (l : List U) : U :=
    termsem mem (sigIn c).2 i (assign mem (sortedVars (h_typeof t)) l,fun _ => arb) t
  let γ : TmAss U := ws.foldr (fun q γ => update q.1 (value q.2) γ) i.2
  have same : EqualOn (sigIn c) i (i.1,γ) := ⟨fun _ _ => rfl,fun n h => specOther value i.2 fun k => by
    obtain ⟨q,hq,e⟩ := List.mem_map.mp k
    subst e
    exact fresh q hq h⟩
  have valueOf (q) (k : q ∈ ws) (τ σ) : γ q.1 ((sortedVars (h_typeof q.2)).map τ) =
      termsem mem (sigIn c).2 i (τ,σ) q.2 := by
    refine (congrFun (specAt value i.2 nd q k) _).trans ?_
    exact (termTyvars std i q.2 _ (term q k) fun x hx =>
      assignMap τ _ x ((memSorted _ x).mpr ((closed q k).2 x hx))).trans (closedSem (closed q k).1 _ _ _)
  have new := interpExtends ok (u := .ConstSpec ws p) m same (fun _ h => nomatch h) fun p' hp τ hτ => by
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp (show p' ∈ ws.map decl from hp)
    obtain ⟨σ,hv⟩ := someVal m.1 hτ
    change mem (γ q.1 ((sortedVars (h_typeof q.2)).map τ)) _
    rw [valueOf q k τ σ]
    exact termMem st m.1 m.2.1.1 q.2 σ hv (term q k)
  refine ⟨_,same,modelExtends ok step m same new fun t ht => ?_⟩
  cases List.mem_singleton.mp (show t ∈ [h_VSUBST (ws.map repl) p] from ht)
  intro v ⟨hv,_⟩
  have good := replacements (c := c) (p := p) nd fun q k => (specification step proof nd).1 _ (List.mem_map.mpr ⟨q,k,rfl⟩)
  have env := envTypes good
  have hw := substValuation st new.1 new.2.1 hv good
  have hw := valRestrict (s := sigIn c) (s' := sigIn (.ConstSpec ws p::c)) (liftType step) same hw
  refine (substSem _ _ _ p (boundOf wf.2.1.ok) _ env v.2).trans ((termSame std (within step) same v.1 p _ wf.2.1.ok).trans ?_)
  refine (provesSound st proof).2.2.2.2 i m _ ⟨hw,fun t ht => ?_⟩
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp ht
  refine (equationTrue st (structureOf ok m hw) (hyp q k).ok).mpr ?_
  change termsem mem _ _ v (Monadic.Proof.image (ws.map repl) (.Var q.1 (h_typeof q.2))) = _
  rw [Monadic.Proof.image, imageRepl _ q k, declaredSem (firstNew (tms c) nd q k)]
  exact valueOf q k _ _

/- Type definitions. -/

theorem typeDefinitionSound (st : IsSetTheory mem) {c n p abs rep w} (ok : TheoryValid c)
    (step : h_updates (.TypeDefn n p abs rep) c) (proof : h_proves (theoryOf c,[]) (.Comb p w)) (closed : h_CLOSED p)
    (freshType : ¬fdom (sigIn c).1 n) (freshAbs : ¬fdom (sigIn c).2 abs) (freshRep : ¬fdom (sigIn c).2 rep)
    (ne : abs ≠ rep) : SoundUpdate mem c (.TypeDefn n p abs rep) := fun i m => by
  classical
  have std := ok.2.2
  have wf := (sequentTyped proof).2.1
  have parts := (Synth.Syntax.term_ok_def.2.2.1 _ p w).mp wf.ok
  have hp := parts.1
  have hw := parts.2.1
  obtain ⟨a,b,ep,ew,eb⟩ := combTypes wf.ok
  have isBool : b = h_bool_ty := eb.symm.trans (readTypeInj ((readTypeof _).trans wf.type))
  subst isBool
  have ea : a = Synth.h_domain (h_typeof p) := by rw [ep]; rfl
  have okA : h_type_ok (sigIn c).1 a := ew ▸ typeOk std hw
  have varsA (x) (k : x ∈ h_tyvars a) : x ∈ h_tvars p := typeofVars hp x (by
    rw [ep]; exact (memTyvars _ _ _).mpr ⟨a,List.mem_cons_self,k⟩)
  let vs := parameters p
  let A : H_type := .Tyapp n (vs.map H_type.Tyvar)
  -- The representing type, the predicate and the subset that it selects.
  let S (τ : TyVal U) : U := typesem i.1 τ a
  let P (τ : TyVal U) : U := termsem mem (sigIn c).2 i (τ,fun _ => arb) p
  let D (τ : TyVal U) : U := separate mem (S τ) fun x => apply mem (P τ) x = trueSet mem
  let F (τ : TyVal U) (x : U) : U := if apply mem (P τ) x = trueSet mem then x else Classical.epsilon fun y => mem y (D τ)
  let back (l : List U) : TyVal U := assign mem vs l
  have backP (τ) : P (back (vs.map τ)) = P τ :=
    termTyvars std i p _ hp fun x k => assignMap τ vs x ((memParameters p x).mpr k)
  have backS (τ) : S (back (vs.map τ)) = S τ :=
    typesemVars a fun x k => assignMap τ vs x ((memParameters p x).mpr (varsA x k))
  have backD (τ) : D (back (vs.map τ)) = D τ := by simp only [D, backP, backS]
  have backF (τ) : F (back (vs.map τ)) = F τ := by funext x; simp only [F, backP, backD]
  have predMem {τ} (hτ : IsTypeValuation mem τ) : mem (P τ) (funspace mem (S τ) (two mem)) := by
    obtain ⟨σ,hv⟩ := someVal m.1 hτ
    have h := termMem st m.1 m.2.1.1 p σ hv hp
    rw [ep, typesemFun m.2.1.1, typesemBool m.2.1.1, closedSem closed τ σ fun _ => arb] at h
    exact h
  have some {τ} (hτ : IsTypeValuation mem τ) : inhabited mem (D τ) := by
    obtain ⟨σ,hv⟩ := someVal m.1 hτ
    have t : apply mem (termsem mem (sigIn c).2 i (τ,σ) p) (termsem mem (sigIn c).2 i (τ,σ) w) = trueSet mem :=
      (provesSound st proof).2.2.2.2 i m (τ,σ) ⟨hv,fun _ h => nomatch h⟩
    have h := termMem st m.1 m.2.1.1 w σ hv hw
    rw [closedSem closed τ σ fun _ => arb] at t
    rw [ew] at h
    exact ⟨_,(memSep st).mpr ⟨h,t⟩⟩
  have inD {τ x} (hτ : IsTypeValuation mem τ) (hx : mem x (S τ)) : mem (F τ x) (D τ) := by
    by_cases e : apply mem (P τ) x = trueSet mem
    · exact (congrArg (mem · _) (ite_eq_left e)).mpr ((memSep st).mpr ⟨hx,e⟩)
    · exact (congrArg (mem · _) (ite_eq_right e)).mpr (Classical.epsilon_spec (some hτ))
  let δ : TyAss U := update n (fun l => D (back l)) i.1
  let γ : TmAss U := update abs (fun l => abstract mem (S (back l)) (D (back l)) (F (back l)))
    (update rep (fun l => abstract mem (D (back l)) (S (back l)) id) i.2)
  have same : EqualOn (sigIn c) i (δ,γ) :=
    ⟨fun k h => updOther (by intro e; subst e; exact freshType h) _ _,
     fun k h => (updOther (by intro e; subst e; exact freshAbs h) _ _).trans
      (updOther (by intro e; subst e; exact freshRep h) _ _)⟩
  have types := stdSame std m.2.1.1 same
  have semA (τ) : typesem δ τ A = D τ := by
    rw [typesemApp, List.map_map]
    change update n _ i.1 n _ = _
    rw [updSame]
    refine (congrArg (fun l => D (back l)) (List.map_congr_left fun x _ => ?_)).trans (backD τ)
    exact typesem.eq_1 δ τ x
  have semS (τ) : typesem δ τ a = S τ := typeSame same τ a okA
  have absAt (τ : TyVal U) : γ abs (vs.map τ) = abstract mem (S τ) (D τ) (F τ) := by
    refine (congrFun (updSame abs _ _) _).trans ?_
    change abstract mem (S (back (vs.map τ))) (D (back (vs.map τ))) (F (back (vs.map τ))) = _
    rw [backS, backD, backF]
  have repAt (τ : TyVal U) : γ rep (vs.map τ) = abstract mem (D τ) (S τ) id := by
    refine (congrFun ((updOther ne _ _).trans (updSame rep _ _)) _).trans ?_
    change abstract mem (D (back (vs.map τ))) (S (back (vs.map τ))) id = _
    rw [backS, backD]
  have varsNew (x) : x ∈ h_tyvars A ↔ x ∈ h_tvars p := by
    rw [memTyvars]
    exact ⟨fun ⟨t,k,h⟩ => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp k
      exact varOnly h ▸ (memParameters p y).mp hy,
      fun h => ⟨_,List.mem_map.mpr ⟨x,(memParameters p x).mpr h,rfl⟩,varSelf x⟩⟩
  have sortAbs : sortedVars (h_mk_fun_ty a A) = vs := sortSame fun x => (memTyvars _ _ x).trans
    ⟨fun ⟨t,k,h⟩ => by
      rcases List.mem_cons.mp k with rfl | k
      · exact varsA x h
      · exact (varsNew x).mp (List.mem_singleton.mp k ▸ h),
     fun h => ⟨A,.tail _ List.mem_cons_self,(varsNew x).mpr h⟩⟩
  have sortRep : sortedVars (h_mk_fun_ty A a) = vs := sortSame fun x => (memTyvars _ _ x).trans
    ⟨fun ⟨t,k,h⟩ => by
      rcases List.mem_cons.mp k with rfl | k
      · exact (varsNew x).mp h
      · exact varsA x (List.mem_singleton.mp k ▸ h),
     fun h => ⟨A,List.mem_cons_self,(varsNew x).mpr h⟩⟩
  have new := interpExtends ok (u := .TypeDefn n p abs rep) m same (fun p' h l _ hl => by
      cases List.mem_singleton.mp (show p' ∈ [(n,(h_tvars p).length)] from h)
      change inhabited mem (update n _ i.1 n l)
      rw [updSame]
      exact some (assignVal st vs l hl)) fun p' h τ hτ => by
    have h : p' ∈ [(abs,h_mk_fun_ty a A),(rep,h_mk_fun_ty A a)] := ea ▸ h
    rcases List.mem_cons.mp h with rfl | h
    · change mem (γ abs ((sortedVars (h_mk_fun_ty a A)).map τ)) (typesem δ τ (h_mk_fun_ty a A))
      rw [sortAbs, absAt, typesemFun types, semA, semS]
      exact abstractMem st fun x hx => inD hτ hx
    · cases List.mem_singleton.mp h
      change mem (γ rep ((sortedVars (h_mk_fun_ty A a)).map τ)) (typesem δ τ (h_mk_fun_ty A a))
      rw [sortRep, repAt, typesemFun types, semA, semS]
      exact abstractMem st fun x hx => ((memSep st).mp hx).1
  refine ⟨_,same,modelExtends ok step m same new fun t ht => ?_⟩
  have valid := (typeDefinition step ok proof ne).2 t ht
  let absC : H_term := .Const abs (h_mk_fun_ty a A)
  let repC : H_term := .Const rep (h_mk_fun_ty A a)
  have laws (b) (e : b = Synth.h_domain (h_typeof p)) :
      let f : H_term := .Const abs (h_mk_fun_ty b A)
      let g : H_term := .Const rep (h_mk_fun_ty A b)
      t ∈ [h_equation (.Comb f (.Comb g (.Var (lit "a") A))) (.Var (lit "a") A),
        h_equation (.Comb p (.Var (lit "r") b)) (h_equation (.Comb g (.Comb f (.Var (lit "r") b))) (.Var (lit "r") b))] := by
    subst e; exact ht
  have ht := laws a ea
  intro v ⟨hv,_⟩
  have str : IsStructure mem (sigIn (.TypeDefn n p abs rep::c)) (δ,γ) v := ⟨newStd step ok,new.2,new.1,hv⟩
  have entries (q) (k : q ∈ [(abs,h_mk_fun_ty a A),(rep,h_mk_fun_ty A a)]) :
      (sigIn (.TypeDefn n p abs rep::c)).2.val q.1 q.2 := by
    have here : (sigIn (.TypeDefn n p abs rep::c)).2.val = firstBinding ([(abs,h_mk_fun_ty a A),(rep,h_mk_fun_ty A a)] ++ tms c) := by
      rw [ea]; rfl
    rw [here]
    rcases List.mem_cons.mp k with rfl | k
    · exact .inl ⟨rfl,rfl⟩
    · cases List.mem_singleton.mp k
      exact .inr ⟨Ne.symm ne,.inl ⟨rfl,rfl⟩⟩
  have semAbs : termsem mem (sigIn (.TypeDefn n p abs rep::c)).2 (δ,γ) v absC = abstract mem (S v.1) (D v.1) (F v.1) := by
    refine (declaredSem (entries _ List.mem_cons_self) v).trans ?_
    change γ abs ((sortedVars (h_mk_fun_ty a A)).map v.1) = _
    rw [sortAbs, absAt]
  have semRep : termsem mem (sigIn (.TypeDefn n p abs rep::c)).2 (δ,γ) v repC = abstract mem (D v.1) (S v.1) id := by
    refine (declaredSem (entries _ (.tail _ List.mem_cons_self)) v).trans ?_
    change γ rep ((sortedVars (h_mk_fun_ty A a)).map v.1) = _
    rw [sortRep, repAt]
  have repApp {x} (hx : mem x (D v.1)) : apply mem (abstract mem (D v.1) (S v.1) id) x = x :=
    applyAbstract st hx ((memSep st).mp hx).1
  have absApp {x} (hx : mem x (S v.1)) : apply mem (abstract mem (S v.1) (D v.1) (F v.1)) x = F v.1 x :=
    applyAbstract st hx (inD hv.1 hx)
  rcases List.mem_cons.mp ht with rfl | ht
  · refine (equationTrue st str valid.ok).mpr ?_
    change apply mem (termsem mem _ _ v absC) (apply mem (termsem mem _ _ v repC) (v.2 (lit "a",A))) = v.2 (lit "a",A)
    have hx : mem (v.2 (lit "a",A)) (D v.1) := by
      rw [← semA]
      exact termMem st new.1 types (.Var (lit "a") A) v.2 hv (eqParts valid.ok).2.1
    rw [semAbs, semRep, repApp hx, absApp ((memSep st).mp hx).1]
    exact ite_eq_left ((memSep st).mp hx).2
  · cases List.mem_singleton.mp ht
    have inner := (eqParts valid.ok).2.1
    refine (equationTrue st str valid.ok).mpr ?_
    rw [equationSem st str inner]
    change apply mem (termsem mem _ _ v p) (v.2 (lit "r",a)) = boolean mem
      (apply mem (termsem mem _ _ v repC) (apply mem (termsem mem _ _ v absC) (v.2 (lit "r",a))) = v.2 (lit "r",a))
    have hy : mem (v.2 (lit "r",a)) (S v.1) := by
      rw [← semS]
      exact termMem st new.1 types (.Var (lit "r") a) v.2 hv (eqParts inner).2.1
    rw [semAbs, semRep, absApp hy, repApp (inD hv.1 hy)]
    have sp : termsem mem (sigIn (.TypeDefn n p abs rep::c)).2 (δ,γ) v p = P v.1 :=
      (termSame std (within step) same v.1 p v.2 hp).trans (closedSem closed _ _ _)
    rw [sp]
    by_cases e : apply mem (P v.1) (v.2 (lit "r",a)) = trueSet mem
    · rw [e]
      exact ((booleanTrue st).mpr (ite_eq_left e)).symm
    · have no : F v.1 (v.2 (lit "r",a)) ≠ v.2 (lit "r",a) := fun k => by
        have h := inD hv.1 hy
        rw [k] at h
        exact e ((memSep st).mp h).2
      have isFalse := ((memBoolset st).mp (applyMem st hy (predMem hv.1))).resolve_left e
      rw [isFalse]
      exact (ite_eq_right no).symm

end Hol2Lean.Candle.Semantics
