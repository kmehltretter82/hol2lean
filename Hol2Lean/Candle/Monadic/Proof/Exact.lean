import Hol2Lean.Candle.Monadic.Proof.Contracts

/- Exact results of the theory updates on valid inputs, and their failures
   on a name that is already taken. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_typeof h_VFREE_IN h_VSUBST h_updates h_equation h_tvars h_CLOSED h_TERM_IMAGE)

/-- A substitution that only replaces variables absent from t keeps t. -/
theorem substAway : ∀ t, Bound t → ∀ i : Env, (∀ p ∈ i, ¬h_VFREE_IN p.2 t) → h_VSUBST i t = t
  | .Var n a, _, i, h => by
    rw [Synth.Syntax.VSUBST_def.1]
    induction i with
    | nil => rfl
    | cons p i ih =>
      have ne : ¬p.2 = .Var n a := fun e => h p List.mem_cons_self e.symm
      obtain ⟨u,v⟩ := p
      rw [revAssocd]
      exact (ite_eq_right ne).trans (ih fun q m => h q (.tail _ m))
  | .Const .., _, _, _ => rfl
  | .Comb f x, ok, i, h => by
    rw [Synth.Syntax.VSUBST_def.2.2.1, substAway f ok.1 i fun p m k => h p m (.inl k),
      substAway x ok.2 i fun p m k => h p m (.inr k)]
  | .Abs v b, ok, i, h => by
    have away : ∀ p ∈ dropVar v i, ¬h_VFREE_IN p.2 b := fun p m k =>
      have m := inFilter.mp m
      h p m.1 ⟨fun e => m.2 e.symm,k⟩
    obtain ⟨⟨n,a,rfl⟩,ok⟩ := ok
    rcases underAbs i n a b with ⟨_,e⟩ | ⟨_,⟨⟨p,m,k⟩,_⟩,_⟩
    · rw [e, substAway b ok _ away]
    · exact absurd k.2 (away p m)

theorem newTypeRun {c s n} (hs : h_STATE c s) (k) (fresh : lookup (h_the_type_constants s) n = none) :
    h_new_type (n,k) s = (.success (),recorded (.NewType n k) s) ∧ h_updates (.NewType n k) c := by
  obtain ⟨T,C,A,X,O⟩ := s
  refine ⟨?_,Synth.Syntax.updates_rules.2.2.2.1 _ c n (absent (lookupNone.mp fresh) hs.2.2.1)⟩
  rw [Monadic.Facts.new_type_def]
  exact ignoreSuccess (addTypeFresh (T := T) fresh)

/-- A taken name is rejected whatever the arity. -/
theorem newTypeTaken {s n a} (k) (taken : lookup (h_the_type_constants s) n = some a) :
    ∃ e, h_new_type (n,k) s = (.failure e,s) := by
  obtain ⟨T,C,A,X,O⟩ := s
  rw [Monadic.Facts.new_type_def]
  rcases addType n k T C A X O with ⟨free,_⟩ | ⟨e,run⟩
  · exact nomatch (lookupNone.mpr free).symm.trans taken
  · exact ⟨e,ignoreFailure run⟩

theorem newConstantRun {c s n a} (hs : h_STATE c s) (ha : h_TYPE c a)
    (fresh : lookup (h_the_term_constants s) n = none) :
    h_new_constant (n,a) s = (.success (),recorded (.NewConst n a) s) ∧ h_updates (.NewConst n a) c := by
  obtain ⟨T,C,A,X,O⟩ := s
  have away := lookupNone.mp fresh
  refine ⟨?_,Synth.Syntax.updates_rules.2.1 c n a ⟨absent away hs.2.2.2.1,ha⟩⟩
  rw [Monadic.Facts.new_constant_def]
  exact ignoreSuccess (addConstantsFresh (l := [(n,a)]) (C := C) (List.pairwise_singleton _ _)
    fun m k => List.mem_singleton.mp k ▸ away)

theorem newConstantTaken {s n a b} (taken : lookup (h_the_term_constants s) n = some b) :
    ∃ e, h_new_constant (n,a) s = (.failure e,s) := by
  obtain ⟨T,C,A,X,O⟩ := s
  rw [Monadic.Facts.new_constant_def]
  rcases addConstants [(n,a)] T C A X O with ⟨_,free,_⟩ | ⟨e,run⟩
  · exact nomatch (lookupNone.mpr (free n List.mem_cons_self)).symm.trans taken
  · exact ⟨e,ignoreFailure run⟩

/-- The equation that defines n as t, as the caller writes it. -/
noncomputable def defining (n : MLString) (t : H_term) := h_equation (.Var n (h_typeof t)) t

/-- Defining n as a closed term t returns ⊢ n = t for the new constant. -/
theorem definitionRun {c s n t} (hs : h_STATE c s) (ht : h_TERM c t) (closed : h_CLOSED t)
    (vars : ∀ v ∈ h_tvars t, v ∈ Synth.h_tyvars (h_typeof t))
    (fresh : lookup (h_the_term_constants s) n = none) :
    h_new_basic_definition (defining n t) s =
      (.success (.Sequent [] (h_equation (.Const n (h_typeof t)) t)),
        recorded (.ConstSpec [(n,t)] (defining n t)) s) ∧
    h_updates (.ConstSpec [(n,t)] (defining n t)) c ∧
    h_THM (.ConstSpec [(n,t)] (defining n t)::c) (.Sequent [] (h_equation (.Const n (h_typeof t)) t)) := by
  have std := standardSig hs.2.1
  have hv : h_TERM c (.Var n (h_typeof t)) := (typing std t ht).2
  have ok : h_TERM c (defining n t) := eqTerm std hv ht rfl
  let w : Witness := ((n,h_typeof t),t)
  have assumed : h_ASSUME (defining n t) s = (.success (.Sequent ([w].map witnessEq) (defining n t)),s) := by
    rw [assumeRun ok hs, cond, ite_eq_left (show h_typeof (defining n t) = h_bool_ty from rfl)]; rfl
  have p := (assumeCorrect ok hs assumed).2 _ rfl
  have spec : Specifies s [w] (defining n t) := by
    refine ⟨fun x m => ?_,fun m a k => ?_,List.pairwise_singleton _ _,fun m k => ?_⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨rfl,closed,vars⟩
    · rcases k with (k | k) | k
      · exact nomatch k
      · obtain ⟨rfl,rfl⟩ := H_term.Var.inj k
        exact List.mem_singleton.mpr rfl
      · exact absurd k (closed m a)
    · obtain rfl := List.mem_singleton.mp k
      exact lookupNone.mp fresh
  have result : specified [w] (defining n t) = .Sequent [] (h_equation (.Const n (h_typeof t)) t) := by
    have keep : h_VSUBST [(.Const n (h_typeof t),.Var n (h_typeof t))] t = t :=
      substAway t (boundTerm ht) _ fun q m => by
        obtain rfl := List.mem_singleton.mp m
        exact closed _ _
    have swap : h_VSUBST [(.Const n (h_typeof t),.Var n (h_typeof t))] (.Var n (h_typeof t)) =
        .Const n (h_typeof t) := ite_eq_left rfl
    have split : h_VSUBST [(.Const n (h_typeof t),.Var n (h_typeof t))] (defining n t) =
        .Comb (.Comb (equals (h_typeof t)) (h_VSUBST [(.Const n (h_typeof t),.Var n (h_typeof t))]
          (.Var n (h_typeof t)))) (h_VSUBST [(.Const n (h_typeof t),.Var n (h_typeof t))] t) := rfl
    exact congrArg (H_thm.Sequent []) (split.trans (by rw [keep, swap]; rfl))
  have h := specificationRun p hs spec
  rw [result] at h
  refine ⟨?_,h.2⟩
  rw [Monadic.Facts.new_basic_definition_def, bindSuccess assumed]
  exact h.1

/- Rejected definitions. The state never changes. -/

private theorem mapFails {s e} {f : α → M H_hol_refs β H_hol_exn} {x : α} {l}
    (h : f x s = (.failure e,s)) : h_map f (x::l) s = (.failure e,s) := by
  rw [h_map]; exact bindFailure h _

/-- A witness must be closed, and its type must mention its type variables. -/
theorem definitionRejected {c s n t} (hs : h_STATE c s) (ht : h_TERM c t)
    (bad : ¬(h_CLOSED t ∧ ∀ v ∈ h_tvars t, v ∈ Synth.h_tyvars (h_typeof t))) :
    ∃ e, h_new_basic_definition (defining n t) s = (.failure e,s) := by
  have std := standardSig hs.2.1
  have ok : h_TERM c (defining n t) := eqTerm std (typing std t ht).2 ht rfl
  have assumed : h_ASSUME (defining n t) s = (.success (.Sequent [defining n t] (defining n t)),s) := by
    rw [assumeRun ok hs, cond, ite_eq_left (show h_typeof (defining n t) = h_bool_ty from rfl)]; rfl
  have stop : ∃ e, readWitness (defining n t) s = (.failure e,s) := by
    rw [readWitness, defining, bindSuccess (destEqRun _ _ s)]
    dsimp only [uncurry]
    rw [bindSuccess (destVar n _ s)]
    dsimp only [uncurry]
    by_cases closed : h_CLOSED t
    · rw [skip (not_not_intro ((freesinAll t []).mpr fun n a k => absurd k (closed n a))),
        pick fun sub => bad ⟨closed,(subsetEq t _).mp sub⟩]
      exact ⟨_,rfl⟩
    · rw [pick fun h => closed (closedOf h)]
      exact ⟨_,rfl⟩
  obtain ⟨e,stop⟩ := stop
  refine ⟨e,?_⟩
  rw [Monadic.Facts.new_basic_definition_def, bindSuccess assumed, Monadic.Facts.new_specification_def]
  exact bindFailure (mapFails (f := readWitness) stop) _

/-- A defined name must be new. -/
theorem definitionTaken {c s n t a} (hs : h_STATE c s) (ht : h_TERM c t)
    (taken : lookup (h_the_term_constants s) n = some a) :
    ∃ e, h_new_basic_definition (defining n t) s = (.failure e,s) := by
  by_cases good : h_CLOSED t ∧ ∀ v ∈ h_tvars t, v ∈ Synth.h_tyvars (h_typeof t)
  case neg => exact definitionRejected hs ht good
  have std := standardSig hs.2.1
  have ok : h_TERM c (defining n t) := eqTerm std (typing std t ht).2 ht rfl
  let w : Witness := ((n,h_typeof t),t)
  have assumed : h_ASSUME (defining n t) s = (.success (.Sequent ([w].map witnessEq) (defining n t)),s) := by
    rw [assumeRun ok hs, cond, ite_eq_left (show h_typeof (defining n t) = h_bool_ty from rfl)]; rfl
  have defines : ∀ x ∈ [w], readWitness (witnessEq x) s = (.success x,s) := fun x m => by
    obtain rfl := List.mem_singleton.mp m
    exact witnessRun ⟨rfl,good⟩ s
  have free : h_freesin ([w].map Prod.fst |>.map (uncurry H_term.Var)) (defining n t) :=
    (freesinAll _ _).mpr fun m a k => by
      rcases k with (k | k) | k
      · exact nomatch k
      · exact List.mem_singleton.mpr k.symm
      · exact absurd k (good.1 m a)
  obtain ⟨T,C,A,X,O⟩ := s
  rcases addConstants ([w].map Prod.fst) T C A X O with ⟨_,fresh,_⟩ | ⟨e,run⟩
  · exact nomatch (lookupNone.mpr (fresh n List.mem_cons_self)).symm.trans taken
  refine ⟨e,?_⟩
  rw [Monadic.Facts.new_basic_definition_def, bindSuccess assumed, Monadic.Facts.new_specification_def]
  change stExBind (h_map readWitness ([w].map witnessEq)) _ _ = _
  rw [bindSuccess (mapRuns [w] defines)]
  simp only [letIn]
  rw [skip (not_not_intro free)]
  exact ignoreFailure run

/-- The three names of a type definition must be new, and the two constants
    must differ. -/
theorem typeDefinitionRejected {s n abs rep t}
    (bad : lookup (h_the_type_constants s) n ≠ none ∨ lookup (h_the_term_constants s) abs ≠ none ∨
      lookup (h_the_term_constants s) rep ≠ none ∨ abs = rep) :
    ∃ e, h_new_basic_type_definition (n,abs,rep,t) s = (.failure e,s) := by
  obtain ⟨l,q⟩ := t
  rw [Monadic.Facts.new_basic_type_definition_def]
  simp only [h_thm_CASE]
  rcases arityRun n s with ⟨_,_,rn⟩ | ⟨fn,_,rn⟩ <;>
    rcases constRun abs s with ⟨_,_,ra⟩ | ⟨fa,_,ra⟩ <;>
    rcases constRun rep s with ⟨_,_,rr⟩ | ⟨fr,_,rr⟩ <;>
    rw [bindSuccess (op := canM _ _) (by first | exact canSuccess rn | exact canFailure rn),
      bindSuccess (op := canM _ _) (by first | exact canSuccess ra | exact canFailure ra),
      bindSuccess (op := canM _ _) (by first | exact canSuccess rr | exact canFailure rr)]
  case inr.inr.inr =>
    have same : abs = rep := by simpa [fn,fa,fr] using bad
    rw [skip id, skip (not_or.mpr ⟨id,id⟩), pick same]; exact ⟨_,rfl⟩
  case inr.inl.inl => rw [skip id, pick (.inl trivial)]; exact ⟨_,rfl⟩
  case inr.inl.inr => rw [skip id, pick (.inl trivial)]; exact ⟨_,rfl⟩
  case inr.inr.inl => rw [skip id, pick (.inr trivial)]; exact ⟨_,rfl⟩
  all_goals rw [pick trivial]; exact ⟨_,rfl⟩

/- Term instantiation with a well-typed substitution. -/

private theorem allRun {s} {f : α → M H_hol_refs Prop H_hol_exn} [Nonempty α] :
    ∀ l, (∀ x ∈ l, ∃ p, p ∧ f x s = (.success p,s)) → ∃ p, p ∧ h_forall f l s = (.success p,s)
  | [], _ => ⟨True,trivial,by rw [h_forall]; rfl⟩
  | x::l, h => by
    obtain ⟨p,hp,run⟩ := h x List.mem_cons_self
    obtain ⟨q,hq,rest⟩ := allRun l fun y m => h y (.tail _ m)
    refine ⟨q,hq,?_⟩
    rw [h_forall, bindSuccess run, pick hp]; exact rest

theorem substRun {c i t s} (hi : Terms c i) (ty : ∀ p ∈ i, ∃ n, p.2 = .Var n (h_typeof p.1))
    (ht : h_TERM c t) (hs : h_STATE c s) : h_vsubst i t s = (.success (h_VSUBST i t),s) := by
  have ok := boundTerm ht
  rw [Monadic.Facts.vsubst_def]
  by_cases e : i = []
  · subst e; rw [pick rfl, emptySubst t ok]; rfl
  rw [skip e]
  obtain ⟨p,hp,run⟩ := allRun (s := s) (f := uncurry fun x v => stExBind (h_type_of x) fun a =>
      stExBind (h_dest_var v) fun q => stExReturn (h_type_eq a q.2)) i fun (x,v) m => by
    obtain ⟨n,k⟩ := ty _ m
    have k : v = .Var n (h_typeof x) := k
    subst k
    refine ⟨h_type_eq (h_typeof x) (h_typeof x),(typeEq _ _).mpr rfl,?_⟩
    dsimp only [uncurry]
    rw [bindSuccess (typeRun (hi _ m).1 hs), bindSuccess (destVar _ _ s)]
    rfl
  rw [bindSuccess (op := h_forall _ _) run, pick hp, substAux t ok]
  rfl

theorem instExact {c i l d s} (hi : Terms c i) (ty : ∀ p ∈ i, ∃ n, p.2 = .Var n (h_typeof p.1))
    (p : h_THM c (.Sequent l d)) (hs : h_STATE c s) :
    h_INST i (.Sequent l d) s =
      (.success (.Sequent (h_TERM_IMAGE (h_VSUBST i) l) (h_VSUBST i d)),s) := by
  have ht := theoremTerms c l d p
  rw [Monadic.Facts.INST_def]
  simp only [letIn]
  rw [bindSuccess (op := h_term_image _ l)
      (imageRuns l (orderedProof p) fun t m => substRun hi ty (ht.1 t m) hs),
    bindSuccess (op := h_vsubst i d) (substRun hi ty ht.2 hs)]
  rfl

/-- A replacement must have the type of its variable. -/
theorem substRejected {c s x n a t} (hx : h_TERM c x) (hs : h_STATE c s) (ne : h_typeof x ≠ a) :
    ∃ e, h_vsubst [(x,.Var n a)] t s = (.failure e,s) := by
  have run : h_forall (uncurry fun x v => stExBind (h_type_of x) fun a =>
      stExBind (h_dest_var v) fun q => stExReturn (h_type_eq a q.2)) [(x,H_term.Var n a)] s =
        (.success False,s) := by
    have stop : ¬h_type_eq (h_typeof x) a := fun h => ne ((typeEq _ _).mp h)
    rw [h_forall]
    dsimp only [uncurry]
    rw [bindSuccess (a := h_type_eq (h_typeof x) a)
      (by rw [bindSuccess (typeRun hx hs), bindSuccess (destVar _ _ s)]; rfl), skip stop]
    rfl
  rw [Monadic.Facts.vsubst_def, skip (nofun : ¬[(x,H_term.Var n a)] = []),
    bindSuccess (op := h_forall _ _) run, skip id]
  exact ⟨_,rfl⟩

end Hol2Lean.Candle.Monadic.Proof
