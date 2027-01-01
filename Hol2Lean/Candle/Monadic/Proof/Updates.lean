import Hol2Lean.Candle.Monadic.Proof.Names

/- The two definition rules. Each run records one update, so its theorems
   are axioms of the extended theory. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_typeof h_VFREE_IN h_has_type h_proves h_updates h_TYPE_SUBST
  h_tvars h_equation h_VSUBST)

theorem mapYields {s} {f : α → M H_hol_refs β H_hol_exn} {g : β → α} {Q : β → Prop} :
    ∀ l, (∀ x ∈ l, Yields s (f x) fun w => x = g w ∧ Q w) →
      Yields s (h_map f l) fun ws => l = ws.map g ∧ ∀ w ∈ ws, Q w
  | [], _ => by rw [h_map]; exact .ret ⟨rfl,fun _ m => nomatch m⟩
  | x::l, h => by
    rw [h_map]
    refine Yields.bind (h x List.mem_cons_self) fun w hw => Yields.bind
      (mapYields l fun y m => h y (.tail _ m)) fun ws hs => .ret ⟨?_,fun y m => ?_⟩
    · rw [List.map_cons, ← hw.1, ← hs.1]
    · exact (List.mem_cons.mp m).elim (fun e => e ▸ hw.2) (hs.2 y)

/-- One witness of a specification: a name, its type and the closed term. -/
abbrev Witness := (MLString × H_type) × H_term

noncomputable abbrev witnessEq (w : Witness) := h_equation (.Var w.1.1 w.1.2) w.2

def Defines (w : Witness) :=
  w.1.2 = h_typeof w.2 ∧ Synth.h_CLOSED w.2 ∧ ∀ v ∈ h_tvars w.2, v ∈ Synth.h_tyvars w.1.2

/-- The check that new_specification runs on each hypothesis. -/
noncomputable def readWitness (x : H_term) : M H_hol_refs Witness H_hol_exn :=
  stExBind (h_dest_eq x) (uncurry fun v t => stExBind (h_dest_var v) (uncurry fun n a =>
    cond (¬h_freesin [] t) (h_raise_Failure (strcat (strcat (lit "new_specification: witness for ") n)
        (lit " not closed")))
      (cond (¬h_mlstring_list_subset (h_type_vars_in_term t) (h_tyvars a))
        (h_raise_Failure (strcat (strcat (lit "new_specification: type variables for ") n)
          (lit " not contained in the type")))
        (stExReturn ((n,a),t)))))

theorem subsetEq (t a) : h_mlstring_list_subset (h_type_vars_in_term t) (h_tyvars a) ↔
    ∀ v ∈ h_tvars t, v ∈ Synth.h_tyvars a := by
  rw [Monadic.Facts.mlstring_list_subset_def, typeVars, tyvarsEq]
  constructor <;> intro sub z m
  · have k : h_mlstring_mem z (Synth.h_tyvars a) := sub z m
    rwa [Monadic.Facts.mlstring_mem_thm] at k
  · change h_mlstring_mem z (Synth.h_tyvars a)
    rw [Monadic.Facts.mlstring_mem_thm]
    exact sub z m

theorem destEqRun (x y s) : h_dest_eq (h_equation x y) s = (.success (x,y),s) := by
  rw [Monadic.Facts.dest_eq_def]
  change (cond ((61 : UInt8) = 61) _ _ : M H_hol_refs _ H_hol_exn) s = _
  rw [pick rfl]; rfl

theorem witnessRun {w : Witness} (good : Defines w) (s) :
    readWitness (witnessEq w) s = (.success w,s) := by
  obtain ⟨⟨n,a⟩,t⟩ := w
  rw [readWitness, bindSuccess (destEqRun _ _ s)]
  dsimp only [uncurry]
  rw [bindSuccess (destVar n a s)]
  dsimp only [uncurry]
  rw [skip (not_not_intro ((freesinAll t []).mpr fun n a k => absurd k (good.2.1 n a))),
    skip (not_not_intro ((subsetEq t a).mpr good.2.2))]
  rfl

theorem witnessYields {c s x} (std : Synth.h_is_std_sig (sigOf c)) (ok : Valid (sigOf c) x) :
    Yields s (readWitness x) fun w : Witness => x = witnessEq w ∧ Defines w := by
  refine Yields.bind (destEqYields std ok.ok) fun p hp => ?_
  obtain ⟨v,t⟩ := p
  refine Yields.bind (destVarYields hp.1) fun q hq => ?_
  obtain ⟨n,a⟩ := q
  obtain ⟨_,_,rfl⟩ := hp
  obtain ⟨rfl,_⟩ := hq
  have same : a = h_typeof t := sameType (x := .Var n a) ok
  refine Yields.choose (fun _ => .fail _) fun closed => Yields.choose (fun _ => .fail _) fun sub =>
    .ret ⟨rfl,same,closedOf (Classical.not_not.mp closed),(subsetEq t a).mp (Classical.not_not.mp sub)⟩

theorem mapRuns {s} {f : α → M H_hol_refs β H_hol_exn} {g : β → α} :
    ∀ ws, (∀ w ∈ ws, f (g w) s = (.success w,s)) → h_map f (ws.map g) s = (.success ws,s)
  | [], _ => by rw [List.map_nil, h_map]; rfl
  | w::ws, h => by
    rw [List.map_cons, h_map, bindSuccess (h w List.mem_cons_self),
      bindSuccess (mapRuns ws fun v m => h v (.tail _ m))]
    rfl

theorem ignoreSuccess {m : M σ α ε} {k : M σ β ε} {s t : σ} {a} (run : m s = (.success a,t)) :
    ignoreBind m k s = k t := by simp only [ignoreBind, stExBind, run]

theorem ignoreFailure {m : M σ α ε} {k : M σ β ε} {s t : σ} {e} (run : m s = (.failure e,t)) :
    ignoreBind m k s = (.failure e,t) := bindFailure run _

theorem addDef (u : H_update) (T C A X O) :
    h_add_def u (.hol_refs T C A X O) = ((.success (),.hol_refs T C A (u::X) O) : Exc Unit H_hol_exn × _) := by
  rw [Monadic.Facts.add_def_def H_hol_exn]; rfl

/-- The constants declared by a list of witnesses. -/
abbrev named (ws : List Witness) : List (MLString × H_term) := ws.map fun w => (w.1.1,w.2)

/-- What new_specification needs beyond the theorem itself. -/
structure Specifies (s : H_hol_refs) (ws : List Witness) (p : H_term) : Prop where
  good : ∀ w ∈ ws, Defines w
  free : ∀ n a, h_VFREE_IN (.Var n a) p → (n,a) ∈ ws.map Prod.fst
  nodup : ((ws.map Prod.fst).map Prod.fst).Nodup
  fresh : ∀ n ∈ (ws.map Prod.fst).map Prod.fst, n ∉ (h_the_term_constants s).map Prod.fst

/-- The theorem returned for a specification. Constants replace variables. -/
noncomputable def specified (ws : List Witness) (p : H_term) : H_thm :=
  .Sequent [] (h_VSUBST (ws.map fun w => (.Const w.1.1 w.1.2,.Var w.1.1 w.1.2)) p)

theorem specificationRun {c s ws p'} (p : h_THM c (.Sequent (ws.map witnessEq) p'))
    (hs : h_STATE c s) (ok : Specifies s ws p') :
    h_new_specification (.Sequent (ws.map witnessEq) p') s =
      (.success (specified ws p'),recorded (.ConstSpec (named ws) p') s) ∧
    h_updates (.ConstSpec (named ws) p') c ∧
    h_THM (.ConstSpec (named ws) p'::c) (specified ws p') := by
  have wf := sequentTyped (j := (theoryOf c,ws.map witnessEq)) (t := p') p
  obtain ⟨good,free,nd,fresh⟩ := ok
  obtain ⟨T,C,A,X,O⟩ := s
  let vs := named ws
  -- The recorded type of a witness is its actual type.
  have decls : ws.map Prod.fst = vs.map (uncurry fun n t => (n,h_typeof t)) := by
    rw [List.map_map]
    exact List.map_congr_left fun w m => Prod.ext rfl (good w m).1
  have names : vs.map Prod.fst = (ws.map Prod.fst).map Prod.fst := by
    rw [List.map_map, List.map_map]; rfl
  have hyps : ws.map witnessEq = vs.map (uncurry fun n t => h_equation (.Var n (h_typeof t)) t) := by
    rw [List.map_map]
    exact List.map_congr_left fun w m => by
      change h_equation (.Var w.1.1 w.1.2) w.2 = h_equation (.Var w.1.1 (h_typeof w.2)) w.2
      rw [(good w m).1]
  have step : h_updates (.ConstSpec vs p') c := by
    refine Synth.Syntax.updates_rules.2.2.1 c vs p' ⟨hyps ▸ p,?_,?_,?_,names ▸ nd⟩
    · intro t m
      obtain ⟨_,mq,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mq
      have g := good w mw
      exact ⟨g.2.1,fun z k => g.1 ▸ g.2.2 z k⟩
    · intro n a k
      exact (decls ▸ free n a k : (n,a) ∈ vs.map _)
    · intro n m
      exact absent (fresh n (names ▸ m)) hs.2.2.2.1
  have spec : specified ws p' = .Sequent [] (h_VSUBST (vs.map (uncurry fun n t =>
      (.Const n (h_typeof t),.Var n (h_typeof t)))) p') := by
    rw [specified, List.map_map]
    exact congrArg (fun i => H_thm.Sequent [] (h_VSUBST i p'))
      (List.map_congr_left fun w m => by
        change (H_term.Const w.1.1 w.1.2,H_term.Var w.1.1 w.1.2) =
          (H_term.Const w.1.1 (h_typeof w.2),H_term.Var w.1.1 (h_typeof w.2))
        rw [(good w m).1])
  refine ⟨?_,step,spec ▸ newFact (updatesValid step (contextTheoryOk hs.2.1)) List.mem_cons_self⟩
  rw [Monadic.Facts.new_specification_def]
  change stExBind (h_map readWitness (ws.map witnessEq)) _ _ = _
  rw [bindSuccess (mapRuns ws fun w m => witnessRun (good w m) _)]
  simp only [letIn]
  rw [skip (not_not_intro ((freesinAll _ _).mpr fun n a k =>
      List.mem_map.mpr ⟨(n,a),free n a k,rfl⟩)),
    ignoreSuccess (addConstantsFresh (C := C) nd fresh)]
  change ignoreBind (h_add_def (.ConstSpec vs p')) _ _ = _
  rw [ignoreSuccess (addDef _ _ _ _ _ _), substAux p' (boundTerm wf.2.1.ok), decls,
    List.map_map (f := uncurry fun n t => (n,h_typeof t)), spec]
  rfl

theorem specificationGrows {c s t} (p : h_THM c t) (hs : h_STATE c s) :
    Grows c s (h_new_specification t) fun d th => h_THM d th ∧ assumptions d = assumptions c := by
  obtain ⟨l,p'⟩ := t
  by_cases all : ∃ ws, l = ws.map witnessEq ∧ Specifies s ws p'
  · obtain ⟨ws,rfl,ok⟩ := all
    have h := specificationRun p hs ok
    exact .inr ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩
  have wf := sequentTyped (j := (theoryOf c,l)) (t := p') p
  rw [Monadic.Facts.new_specification_def]
  refine .bind (mapYields (f := readWitness) l fun x m =>
    witnessYields (standardSig hs.2.1) (wf.2.2 x m)) fun ws hw => ?_
  obtain ⟨rfl,good⟩ := hw
  simp only [letIn]
  refine .choose (fun _ => .fail _) fun free => ?_
  have free := (freesinAll _ _).mp (Classical.not_not.mp free)
  obtain ⟨T,C,A,X,O⟩ := s
  obtain ⟨e,run⟩ | ⟨nd,fresh,_⟩ := (addConstants (ws.map Prod.fst) T C A X O).symm
  · exact .inl ⟨e,ignoreFailure run⟩
  refine absurd ⟨ws,rfl,good,fun n a k => ?_,nd,fresh⟩ all
  obtain ⟨q,m,e⟩ := List.mem_map.mp (free n a k)
  obtain ⟨rfl,rfl⟩ := H_term.Var.inj e
  exact m

theorem basicDefinitionGrows {c s t} (ht : h_TERM c t) (hs : h_STATE c s) :
    Grows c s (h_new_basic_definition t) fun d th => h_THM d th ∧ assumptions d = assumptions c := by
  rw [Monadic.Facts.new_basic_definition_def]
  exact .bind (P := h_THM c) (fun _ _ run => assumeCorrect ht hs run) fun _ p => specificationGrows p hs

/-- A well-typed application has a function type at its head. -/
theorem headArrow {c f x} (std : Synth.h_is_std_sig (sigOf c)) (h : h_TERM c (.Comb f x)) :
    ∃ b, h_typeof f = h_mk_fun_ty (h_typeof x) b := by
  have t : Typed (readSig (sigOf c)) (.comb (readTerm f) (readTerm x)) _ :=
    ⟨(readOk _ _).mp h,readHas (typing std _ h).1⟩
  obtain ⟨a,hf,hx⟩ := t.parts
  refine ⟨h_typeof (.Comb f x),typeInj.mp ?_⟩
  rw [readTypeof, hf.type, h_mk_fun_ty, readApp]
  simp only [List.map, readTypeof x, hx.type]
  rfl

theorem combRun {c s f x b} (hf : h_TERM c f) (hx : h_TERM c x) (hs : h_STATE c s)
    (e : h_typeof f = h_mk_fun_ty (h_typeof x) b) :
    h_mk_comb (f,x) s = (.success (.Comb f x),s) :=
  (mkCombRun hf hx hs).elim (fun ⟨_,_,run⟩ => run) fun h => absurd e (h.1 b)

theorem constSuccess {n a s} (h : lookup (h_the_term_constants s) n = some a) :
    h_mk_const (n,[]) s = (.success (.Const n a),s) := by
  rcases mkConstRun n [] s with ⟨b,e,run⟩ | ⟨e,_⟩
  · rw [h] at e; cases e
    rw [run, nilType]
  · rw [h] at e; exact nomatch e

/-- The arguments of a new type operator, as computed by the kernel. -/
theorem sortedVars (p : H_term) :
    (sortList stringLe ((h_type_vars_in_term p).map MLString.bytes)).map MLString.implode =
      (stringSort ((h_tvars p).map MLString.bytes)).map MLString.implode := by
  have nd : (h_tvars p).Nodup := by rw [varsEq]; exact distinct _
  rw [typeVars, sortAgrees]
  exact List.Pairwise.map _ (fun a b ne e => ne (congrArg MLString.implode e)) nd

/-- The new type operator, applied to the type variables of the predicate. -/
noncomputable def wrapped (n : MLString) (P : H_term) := H_type.Tyapp n ((parameters P).map H_type.Tyvar)

/-- abs (rep a) = a, where R is the old type. -/
noncomputable def absLaw (n abs rep : MLString) (P : H_term) (R : H_type) : H_term :=
  h_equation (.Comb (.Const abs (h_mk_fun_ty R (wrapped n P)))
    (.Comb (.Const rep (h_mk_fun_ty (wrapped n P) R)) (.Var (lit "a") (wrapped n P))))
    (.Var (lit "a") (wrapped n P))

/-- P r = (rep (abs r) = r) -/
noncomputable def repLaw (n abs rep : MLString) (P : H_term) (R : H_type) : H_term :=
  h_equation (.Comb P (.Var (lit "r") R))
    (h_equation (.Comb (.Const rep (h_mk_fun_ty (wrapped n P) R))
      (.Comb (.Const abs (h_mk_fun_ty R (wrapped n P))) (.Var (lit "r") R))) (.Var (lit "r") R))

theorem typeDefinitionRun {c s n abs rep P x} (p : h_THM c (.Sequent [] (.Comb P x)))
    (hs : h_STATE c s) (closed : Synth.h_CLOSED P) (freshN : lookup (h_the_type_constants s) n = none)
    (freshA : lookup (h_the_term_constants s) abs = none)
    (freshR : lookup (h_the_term_constants s) rep = none) (ne : abs ≠ rep) :
    h_new_basic_type_definition (n,abs,rep,.Sequent [] (.Comb P x)) s =
      (.success (.Sequent [] (absLaw n abs rep P (h_typeof x)),.Sequent [] (repLaw n abs rep P (h_typeof x))),
        recorded (.TypeDefn n P abs rep) s) ∧
    h_updates (.TypeDefn n P abs rep) c ∧
    h_THM (.TypeDefn n P abs rep::c) (.Sequent [] (absLaw n abs rep P (h_typeof x))) ∧
    h_THM (.TypeDefn n P abs rep::c) (.Sequent [] (repLaw n abs rep P (h_typeof x))) := by
  have std := standardSig hs.2.1
  have valid := contextTheoryOk hs.2.1
  have hq := (theoremTerms c [] _ p).2
  obtain ⟨T,C,A,X,O⟩ := s
  obtain ⟨_,e,_⟩ | ⟨_,_,typeRunN⟩ := arityRun n (.hol_refs T C A X O)
  · exact nomatch freshN.symm.trans e
  obtain ⟨_,e,_⟩ | ⟨_,_,constRunA⟩ := constRun abs (.hol_refs T C A X O)
  · exact nomatch freshA.symm.trans e
  obtain ⟨_,e,_⟩ | ⟨_,_,constRunR⟩ := constRun rep (.hol_refs T C A X O)
  · exact nomatch freshR.symm.trans e
  have split : h_dest_comb (.Comb P x) (.hol_refs T C A X O) = (.success (P,x),.hol_refs T C A X O) := by
    rw [h_dest_comb]; rfl
  have hP : h_TERM c P := hq.1
  have hx : h_TERM c x := hq.2.1
  let u := H_update.TypeDefn n P abs rep
  have step : h_updates u c := Synth.Syntax.updates_rules.2.2.2.2 abs c n P rep x
    ⟨p,closed,absent (lookupNone.mp freshN) hs.2.2.1,absent (lookupNone.mp freshA) hs.2.2.2.1,
      absent (lookupNone.mp freshR) hs.2.2.2.1,ne⟩
  have hs' := recordedState hs step
  have valid' := updatesValid step valid
  have std' := valid'.2.2
  obtain ⟨b,arrow⟩ := headArrow std hq
  have domain : Synth.h_domain (h_typeof P) = h_typeof x := by rw [arrow]; rfl
  let vars := (parameters P).map H_type.Tyvar
  let A' := wrapped n P
  let R := h_typeof x
  let Ca := H_term.Const abs (h_mk_fun_ty R A')
  let Cr := H_term.Const rep (h_mk_fun_ty A' R)
  let va := H_term.Var (lit "a") A'
  let vr := H_term.Var (lit "r") R
  let news (R : H_type) := [(abs,h_mk_fun_ty R A'),(rep,h_mk_fun_ty A' R)]
  let laws (R : H_type) := [absLaw n abs rep P R,repLaw n abs rep P R]
  have consts : Synth.h_consts_of_upd u = news R := by
    change news (Synth.h_domain (h_typeof P)) = _; rw [domain]
  have axs : Synth.h_conexts_of_upd u = laws R := by
    change laws (Synth.h_domain (h_typeof P)) = _; rw [domain]
  have len : vars.length = (h_tvars P).length := (List.length_map _).trans (arity P)
  have final : H_hol_refs.hol_refs ((n,vars.length)::T) (news R ++ C) A (u::X) O =
      recorded u (.hol_refs T C A X O) := by
    change _ = H_hol_refs.hol_refs ((n,(h_tvars P).length)::T) (Synth.h_consts_of_upd u ++ C) A (u::X) O
    rw [consts, len]
  have findA : lookup (h_the_term_constants (recorded u (.hol_refs T C A X O))) abs =
      some (h_mk_fun_ty R A') := by
    change lookup (Synth.h_consts_of_upd u ++ C) abs = _
    rw [consts]; exact ite_eq_left rfl
  have findR : lookup (h_the_term_constants (recorded u (.hol_refs T C A X O))) rep =
      some (h_mk_fun_ty A' R) := by
    change lookup (Synth.h_consts_of_upd u ++ C) rep = _
    rw [consts]; exact (ite_eq_right ne).trans (ite_eq_left rfl)
  have none : Types (u::c) [] := fun _ m => nomatch m
  have ka := constTerm [] valid' none (hs'.2.2.2.1 ▸ findA)
  have kr := constTerm [] valid' none (hs'.2.2.2.1 ▸ findR)
  rw [nilType] at ka kr
  have args := (appOK.mp ka.1).2
  have okR : h_TYPE (u::c) R := args R List.mem_cons_self
  have okA : h_TYPE (u::c) A' := args A' (.tail _ List.mem_cons_self)
  have hva : h_TERM (u::c) va := okA
  have hvr : h_TERM (u::c) vr := okR
  have ra : h_TERM (u::c) (.Comb Cr va) := combTerm std' kr.2 hva rfl
  have ara : h_TERM (u::c) (.Comb Ca (.Comb Cr va)) := combTerm std' ka.2 ra rfl
  have ar : h_TERM (u::c) (.Comb Ca vr) := combTerm std' ka.2 hvr rfl
  have rar : h_TERM (u::c) (.Comb Cr (.Comb Ca vr)) := combTerm std' kr.2 ar rfl
  have pr : h_TERM (u::c) (.Comb P vr) := combTerm std' (liftTerm step P hP) hvr arrow
  have law : ∀ t ∈ laws R, h_THM (u::c) (.Sequent [] t) := fun t m =>
    newFact valid' (List.mem_append_right _ (axs ▸ m))
  have made : h_mk_type (n,vars) (.hol_refs ((n,vars.length)::T) C A X O) =
      (.success A',.hol_refs ((n,vars.length)::T) C A X O) :=
    (mkTypeRun n vars _).elim And.right fun h => absurd (ite_eq_left rfl) h.1
  refine ⟨?_,step,law _ List.mem_cons_self,law _ (.tail _ List.mem_cons_self)⟩
  rw [Monadic.Facts.new_basic_type_definition_def]
  simp only [h_thm_CASE]
  rw [bindSuccess (op := canM _ _) (canFailure typeRunN), bindSuccess (op := canM _ _) (canFailure constRunA),
    bindSuccess (op := canM _ _) (canFailure constRunR), skip id, skip (not_or.mpr ⟨id,id⟩),
    skip ne, skip (not_not_intro trivial), bindSuccess (op := h_try _ _ _) (trySuccess (f := h_dest_comb) split)]
  dsimp only [uncurry]
  rw [skip (not_not_intro ((freesinAll P []).mpr fun n a k => absurd k (closed n a)))]
  simp only [letIn, sortedVars]
  rw [bindSuccess (op := h_type_of _) (typeRun hx hs)]
  have fresh : ∀ k ∈ (news R).map Prod.fst, k ∉ C.map Prod.fst := fun k m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact lookupNone.mp freshA
    · obtain rfl := List.mem_singleton.mp m
      exact lookupNone.mp freshR
  have nd : ((news R).map Prod.fst).Nodup := List.nodup_cons.mpr
    ⟨fun m => ne (List.mem_singleton.mp m),List.nodup_cons.mpr ⟨nofun,.nil⟩⟩
  change ignoreBind (h_add_type (n,vars.length)) (stExBind (h_mk_type (n,vars)) _) _ = _
  rw [ignoreSuccess (addTypeFresh (T := T) freshN), bindSuccess (op := h_mk_type _) made]
  change ignoreBind (h_add_constants (news R)) (ignoreBind (h_add_def u) _) _ = _
  rw [ignoreSuccess (addConstantsFresh nd fresh), ignoreSuccess (addDef _ _ _ _ _ _), final,
    bindSuccess (op := h_mk_const _) (constSuccess findR),
    bindSuccess (op := h_mk_const _) (constSuccess findA),
    bindSuccess (op := stExReturn _) rfl, bindSuccess (op := stExReturn _) rfl]
  change stExBind (h_mk_comb (Cr,va)) _ _ = _
  rw [bindSuccess (op := h_mk_comb _) (combRun kr.2 hva hs' rfl)]
  change stExBind (h_safe_mk_eq (.Comb Ca (.Comb Cr va)) va) _ _ = _
  rw [bindSuccess (op := h_safe_mk_eq _ _) (safeRun ara hs' va)]
  change stExBind (h_mk_comb (Ca,vr)) _ _ = _
  rw [bindSuccess (op := h_mk_comb _) (combRun ka.2 hvr hs' rfl),
    bindSuccess (op := h_mk_comb _) (combRun kr.2 ar hs' rfl)]
  change stExBind (h_safe_mk_eq (.Comb Cr (.Comb Ca vr)) vr) _ _ = _
  rw [bindSuccess (op := h_safe_mk_eq _ _) (safeRun rar hs' vr)]
  change stExBind (h_safe_mk_eq (.Comb P vr) _) _ _ = _
  rw [bindSuccess (op := h_safe_mk_eq _ _) (safeRun pr hs' _)]
  rfl

theorem typeDefinitionGrows {c s t} (p : h_THM c t) (hs : h_STATE c s) (n abs rep) :
    Grows c s (h_new_basic_type_definition (n,abs,rep,t)) fun d r =>
      (h_THM d r.1 ∧ h_THM d r.2) ∧ assumptions d = assumptions c := by
  obtain ⟨l,q⟩ := t
  by_cases all : ∃ P x, l = [] ∧ q = .Comb P x ∧ Synth.h_CLOSED P ∧
      lookup (h_the_type_constants s) n = none ∧ lookup (h_the_term_constants s) abs = none ∧
      lookup (h_the_term_constants s) rep = none ∧ abs ≠ rep
  · obtain ⟨P,x,rfl,rfl,closed,fn,fa,fr,ne⟩ := all
    have h := typeDefinitionRun p hs closed fn fa fr ne
    exact .inr ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩
  have hq := (theoremTerms c l q p).2
  obtain ⟨T,C,A,X,O⟩ := s
  rw [Monadic.Facts.new_basic_type_definition_def]
  simp only [h_thm_CASE]
  obtain ⟨k,_,run⟩ | ⟨freshN,_,run⟩ := arityRun n (.hol_refs T C A X O)
  · obtain ⟨_,_,ra⟩ | ⟨_,_,ra⟩ := constRun abs (.hol_refs T C A X O) <;>
      obtain ⟨_,_,rr⟩ | ⟨_,_,rr⟩ := constRun rep (.hol_refs T C A X O) <;>
      refine .step (canSuccess run) (.step (by first | exact canSuccess ra | exact canFailure ra)
        (.step (by first | exact canSuccess rr | exact canFailure rr) ?_)) <;>
      exact .choose (fun _ => .fail _) fun h => absurd trivial h
  refine .step (canFailure run) ?_
  obtain ⟨_,_,ra⟩ | ⟨freshA,_,ra⟩ := constRun abs (.hol_refs T C A X O)
  · obtain ⟨_,_,rr⟩ | ⟨_,_,rr⟩ := constRun rep (.hol_refs T C A X O) <;>
      refine .step (canSuccess ra)
        (.step (by first | exact canSuccess rr | exact canFailure rr) ?_) <;>
      exact .choose (fun _ => .fail _) fun _ => .choose (fun _ => .fail _) fun h => absurd (.inl trivial) h
  refine .step (canFailure ra) ?_
  obtain ⟨_,_,rr⟩ | ⟨freshR,_,rr⟩ := constRun rep (.hol_refs T C A X O)
  · refine .step (canSuccess rr) ?_
    exact .choose (fun _ => .fail _) fun _ => .choose (fun _ => .fail _) fun h => absurd (.inr trivial) h
  refine .step (canFailure rr) (.choose (fun h => h.elim) fun _ => .choose (fun h => h.elim nofun nofun)
    fun _ => .choose (fun _ => .fail _) fun ne => .choose (fun _ => .fail _) fun nil => ?_)
  obtain rfl := Classical.not_not.mp nil
  refine .bind (Yields.tried (f := h_dest_comb) (destCombYields hq)) fun r hr => ?_
  obtain ⟨P,x⟩ := r
  obtain ⟨rfl,_⟩ := hr
  exact .choose (fun _ => .fail _) fun closed => absurd
    ⟨P,x,rfl,rfl,closedOf (Classical.not_not.mp closed),freshN,freshA,freshR,ne⟩ all

end Hol2Lean.Candle.Monadic.Proof
