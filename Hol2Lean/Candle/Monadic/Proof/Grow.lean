import Hol2Lean.Candle.Monadic.Proof.Basics

/- Extending the theory. A valid update keeps every derivable sequent, and
   the kernel state follows the context. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_typeof h_VFREE_IN h_has_type h_proves h_updates h_TYPE_SUBST
  h_types_of_upd h_consts_of_upd h_axexts_of_upd h_conexts_of_upd)

theorem axiomIn {c t} (ok : TheoryValid c) (h : (theoryOf c).2 t) : h_THM c (.Sequent [] t) :=
  Synth.Syntax.proves_rules.2.2.2.2.2.2.2.2.2 t (theoryOf c) ⟨ok,h⟩

theorem newFact {c u t} (ok : TheoryValid (u::c)) (h : t ∈ h_axexts_of_upd u ++ h_conexts_of_upd u) :
    h_THM (u::c) (.Sequent [] t) :=
  axiomIn ok (List.mem_append_left _ h)

theorem liftProof {c u} (ok : TheoryValid c) (step : h_updates u c) {l t}
    (h : h_proves (theoryOf c,l) t) : h_proves (theoryOf (u::c),l) t := by
  have new := updatesValid step ok
  refine h (fun j t => j.1 = theoryOf c → h_proves (theoryOf (u::c),j.2) t)
    ⟨fun l x y thy a n k e => ?_,fun p thy k e => ?_,fun b thy a n k e => ?_,
     fun x y l r thy k e => ?_,fun l r p q z thy k e => ?_,fun p l i thy k e => ?_,
     fun p l thy i k e => ?_,fun l r f x g y thy k e => ?_,fun t thy k e => ?_,fun t thy k e => ?_⟩ rfl
  all_goals change thy = theoryOf c at e; subst e
  · exact Synth.Syntax.proves_ABS l x y _ a n ⟨k.1,liftType step a k.2.1,k.2.2 rfl⟩
  · exact Synth.Syntax.proves_rules.2.1 p _ ⟨new,k.2.1,liftTerm step p k.2.2⟩
  · exact Synth.Syntax.proves_BETA b _ a n ⟨new,liftType step a k.2.1,liftTerm step b k.2.2⟩
  · exact Synth.Syntax.proves_DEDUCT_ANTISYM x y l r _ ⟨k.1 rfl,k.2 rfl⟩
  · exact Synth.Syntax.proves_EQ_MP l r p q z _ ⟨k.1 rfl,k.2.1 rfl,k.2.2⟩
  · exact Synth.Syntax.proves_INST p l i _ ⟨fun x y m =>
      let ⟨n,a,e,ty,tm⟩ := k.1 x y m; ⟨n,a,e,ty,liftTerm step y tm⟩,k.2 rfl⟩
  · exact Synth.Syntax.proves_INST_TYPE p l _ i ⟨fun a m => liftType step a (k.1 a m),k.2 rfl⟩
  · exact Synth.Syntax.proves_MK_COMB l r f x g y _ ⟨k.1 rfl,k.2.1 rfl,k.2.2⟩
  · exact Synth.Syntax.proves_REFL t _ ⟨new,liftTerm step t k.2⟩
  · exact axiomIn new (List.mem_append_right _ k.2)

theorem liftThm {c u} (ok : TheoryValid c) (step : h_updates u c) : ∀ t, h_THM c t → h_THM (u::c) t
  | .Sequent _ _, h => liftProof ok step h

/-- The state after recording one update. -/
noncomputable def recorded (u : H_update) : H_hol_refs → H_hol_refs
  | .hol_refs T C A X O => .hol_refs (h_types_of_upd u ++ T) (h_consts_of_upd u ++ C)
      ((h_axexts_of_upd u).map h_lift_tm ++ A) (u::X) O

theorem recordedState {c u s} (hs : h_STATE c s) (step : h_updates u c) :
    h_STATE (u::c) (recorded u s) := by
  obtain ⟨T,C,A,X,O⟩ := s
  obtain ⟨ctx,ext,ty,tm,ax⟩ := hs
  refine ⟨congrArg (u :: ·) ctx,.head ⟨u,rfl,step⟩ ext,congrArg (h_types_of_upd u ++ ·) ty,
    congrArg (h_consts_of_upd u ++ ·) tm,?_⟩
  exact (congrArg ((h_axexts_of_upd u).map h_lift_tm ++ ·) ax).trans List.map_append.symm

/-- The axioms that a context assumes without a definition. -/
noncomputable def assumptions (c : Ctx) : List H_term := (c.map h_axexts_of_upd).flatten

/-- A run either fails and keeps the state, or records one valid update. Old
    theorems remain valid and the result satisfies P in the new context. -/
def Grows (c : Ctx) (s : H_hol_refs) (m : M H_hol_refs α H_hol_exn) (P : Ctx → α → Prop) :=
  (∃ e, m s = (.failure e,s)) ∨
  ∃ a u, m s = (.success a,recorded u s) ∧ h_updates u c ∧ P (u::c) a

theorem Grows.fail {c s} {P : Ctx → α → Prop} (msg) : Grows c s (h_raise_Failure msg) P :=
  .inl ⟨_,rfl⟩

theorem Grows.step {c s} {m : M H_hol_refs α H_hol_exn} {a} {f : α → M H_hol_refs β H_hol_exn}
    {P : Ctx → β → Prop} (run : m s = (.success a,s)) (rest : Grows c s (f a) P) :
    Grows c s (stExBind m f) P := by
  rw [Grows, bindSuccess (op := m) run]; exact rest

theorem Grows.bind {c s} {m : M H_hol_refs α H_hol_exn} {f : α → M H_hol_refs β H_hol_exn}
    {P : α → Prop} {Q : Ctx → β → Prop} (first : Yields s m P)
    (rest : ∀ a, P a → Grows c s (f a) Q) : Grows c s (stExBind m f) Q := by
  match e : m s with
  | (.success a,t) =>
    obtain ⟨rfl,ok⟩ := first _ _ e
    exact .step e (rest a (ok a rfl))
  | (.failure x,t) =>
    obtain ⟨rfl,_⟩ := first _ _ e
    exact .inl ⟨x,bindFailure e f⟩

theorem Grows.choose {c s} {p : Prop} {yes no : M H_hol_refs α H_hol_exn} {P : Ctx → α → Prop}
    (ok : p → Grows c s yes P) (other : ¬p → Grows c s no P) : Grows c s (cond p yes no) P := by
  by_cases h : p
  · rw [cond, ite_eq_left h]; exact ok h
  · rw [cond, ite_eq_right h]; exact other h

theorem Grows.mono {c s} {m : M H_hol_refs α H_hol_exn} {P Q : Ctx → α → Prop}
    (h : Grows c s m P) (k : ∀ d a, P d a → Q d a) : Grows c s m Q :=
  h.imp id fun ⟨a,u,run,step,ok⟩ => ⟨a,u,run,step,k _ _ ok⟩

/-- The statement that HOL4 proves about each update. -/
theorem Grows.contract {c s} {m : M H_hol_refs α H_hol_exn} {P : Ctx → α → Prop}
    (h : Grows c s m P) (hs : h_STATE c s) :
    pairCase (m s) fun r s' => Inputs.excCase r
      (fun a => ∃ u, P (u::c) a ∧ h_STATE (u::c) s' ∧ ∀ t, h_THM c t → h_THM (u::c) t)
      fun _ => s' = s := by
  rcases h with ⟨e,run⟩ | ⟨a,u,run,step,ok⟩
  · rw [run]; rfl
  · rw [run]
    exact ⟨u,ok,recordedState hs step,liftThm (contextTheoryOk hs.2.1) step⟩

/-- The list check for repeated or existing names. -/
theorem firstDup : ∀ l k, h_first_dup l k = none → l.Nodup ∧ ∀ x ∈ l, x ∉ k
  | [], _, _ => ⟨.nil,fun _ h => nomatch h⟩
  | x::l, k, h => by
    rw [h_first_dup] at h
    by_cases m : h_mlstring_mem x k
    · rw [pick m] at h; exact nomatch h
    · rw [skip m] at h
      have ih := firstDup l (x::k) h
      rw [Monadic.Facts.mlstring_mem_thm] at m
      refine ⟨List.nodup_cons.mpr ⟨fun z => ih.2 x z List.mem_cons_self,ih.1⟩,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact m
      · exact fun z => ih.2 y hy (.tail _ z)

theorem noDup : ∀ l k, l.Nodup → (∀ x ∈ l, x ∉ k) → h_first_dup l k = none
  | [], _, _, _ => by rw [h_first_dup]
  | x::l, k, nd, h => by
    have nd := List.nodup_cons.mp nd
    rw [h_first_dup]
    have m : ¬h_mlstring_mem x k := by
      rw [Monadic.Facts.mlstring_mem_thm]; exact h x List.mem_cons_self
    exact (skip m).trans (noDup l (x::k) nd.2 fun y hy z => (List.mem_cons.mp z).elim
      (fun e => nd.1 (e ▸ hy)) (h y (.tail _ hy)))

theorem addConstantsFresh {l : List (MLString × H_type)} {T C A X O} (nd : (l.map Prod.fst).Nodup)
    (fresh : ∀ n ∈ l.map Prod.fst, n ∉ C.map Prod.fst) :
    h_add_constants l (.hol_refs T C A X O) = (.success (),.hol_refs T (l ++ C) A X O) := by
  rw [Monadic.Facts.add_constants_def, bindSuccess (op := h_get_the_term_constants) (a := C) rfl,
    noDup _ _ nd fresh]
  rfl

theorem addConstants (l : List (MLString × H_type)) (T C A X O) :
    ((l.map Prod.fst).Nodup ∧ (∀ n ∈ l.map Prod.fst, n ∉ C.map Prod.fst) ∧
      h_add_constants l (.hol_refs T C A X O) = (.success (),.hol_refs T (l ++ C) A X O)) ∨
    ∃ e, h_add_constants l (.hol_refs T C A X O) = (.failure e,.hol_refs T C A X O) := by
  cases h : h_first_dup (l.map Prod.fst) (C.map Prod.fst) with
  | none =>
    have h := firstDup _ _ h
    exact .inl ⟨h.1,h.2,addConstantsFresh h.1 h.2⟩
  | some n =>
    rw [Monadic.Facts.add_constants_def, bindSuccess (op := h_get_the_term_constants) (a := C) rfl, h]
    exact .inr ⟨_,rfl⟩

theorem addTypeFresh {n k T C A X O} (free : lookup T n = none) :
    h_add_type (n,k) (.hol_refs T C A X O) = (.success (),.hol_refs ((n,k)::T) C A X O) := by
  rw [Monadic.Facts.add_type_def]
  rcases arityRun n (.hol_refs T C A X O) with ⟨j,e,_⟩ | ⟨_,x,run⟩
  · exact nomatch free.symm.trans e
  · rw [bindSuccess (op := canM _ _) (canFailure run), skip id]; rfl

theorem addType (n k T C A X O) :
    (n ∉ T.map Prod.fst ∧
      h_add_type (n,k) (.hol_refs T C A X O) = (.success (),.hol_refs ((n,k)::T) C A X O)) ∨
    ∃ e, h_add_type (n,k) (.hol_refs T C A X O) = (.failure e,.hol_refs T C A X O) := by
  rcases arityRun n (.hol_refs T C A X O) with ⟨j,_,run⟩ | ⟨e,_⟩
  · rw [Monadic.Facts.add_type_def, bindSuccess (op := canM _ _) (canSuccess run), pick trivial]
    exact .inr ⟨_,rfl⟩
  · exact .inl ⟨lookupNone.mp e,addTypeFresh e⟩

theorem absent {c n} {xs : List (MLString × α)} (h : n ∉ xs.map Prod.fst)
    (e : xs = c) : ¬holds n (fdom (alistToFmap c)) := e ▸ fun k => h ((domain n xs).mp k)

theorem newTypeGrows {c s} (hs : h_STATE c s) (n k) :
    Grows c s (h_new_type (n,k)) fun d _ => assumptions d = assumptions c := by
  obtain ⟨T,C,A,X,O⟩ := s
  rw [Monadic.Facts.new_type_def]
  rcases addType n k T C A X O with ⟨free,run⟩ | ⟨e,run⟩
  · refine .inr ⟨(),.NewType n k,?_,Synth.Syntax.updates_rules.2.2.2.1 _ c n (absent free hs.2.2.1),rfl⟩
    simp only [ignoreBind, stExBind, run]
    rfl
  · exact .inl ⟨e,bindFailure run _⟩

theorem newConstantGrows {c s a} (hs : h_STATE c s) (ha : h_TYPE c a) (n) :
    Grows c s (h_new_constant (n,a)) fun d _ => assumptions d = assumptions c := by
  obtain ⟨T,C,A,X,O⟩ := s
  rw [Monadic.Facts.new_constant_def]
  rcases addConstants [(n,a)] T C A X O with ⟨_,free,run⟩ | ⟨e,run⟩
  · refine .inr ⟨(),.NewConst n a,?_,Synth.Syntax.updates_rules.2.1 c n a
      ⟨absent (free n List.mem_cons_self) hs.2.2.2.1,ha⟩,rfl⟩
    simp only [ignoreBind, stExBind, run]
    rfl
  · exact .inl ⟨e,bindFailure run _⟩

theorem newAxiomRun {c s t} (hs : h_STATE c s) (ht : h_TERM c t) (same : h_typeof t = h_bool_ty) :
    h_new_axiom t s = (.success (.Sequent [] t),recorded (.NewAxiom t) s) ∧
      h_updates (.NewAxiom t) c ∧ h_THM (.NewAxiom t::c) (.Sequent [] t) := by
  have ty := (typing (standardSig hs.2.1) t ht).1
  have step : h_updates (.NewAxiom t) c := Synth.Syntax.updates_rules.1 c t ⟨Eq.mp (congrArg (h_has_type t) same) ty,ht⟩
  refine ⟨?_,step,newFact (updatesValid step (contextTheoryOk hs.2.1)) List.mem_cons_self⟩
  rw [Monadic.Facts.new_axiom_def, bindSuccess (typeRun ht hs), cond, ite_eq_left ((typeEq _ _).mpr same)]
  obtain ⟨T,C,A,X,O⟩ := s
  rfl

theorem newAxiomGrows {c s t} (hs : h_STATE c s) (ht : h_TERM c t) :
    Grows c s (h_new_axiom t) fun d th => h_THM d th ∧ assumptions d = t::assumptions c := by
  by_cases same : h_typeof t = h_bool_ty
  · have h := newAxiomRun hs ht same
    exact .inr ⟨_,_,h.1,h.2.1,h.2.2,rfl⟩
  · rw [Monadic.Facts.new_axiom_def]
    exact .step (typeRun ht hs) (.choose (fun h => absurd ((typeEq _ _).mp h) same) fun _ => .fail _)

end Hol2Lean.Candle.Monadic.Proof
