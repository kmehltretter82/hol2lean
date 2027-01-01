import Hol2Lean.Candle.Faithful.Lemmas

/- HOL4's holSyntax in Lean. Every exported statement is certified and proved
   for the Lean definitions that REFL_thm uses. -/
namespace Hol2Lean.Candle.Faithful
open Classical Standard

def datatypes : List Datatype := [
  ⟨"type", "HolType", "typeCase", 2⟩, ⟨"term", "Term", "termCase", 4⟩, ⟨"update", "Update", "updateCase", 5⟩]

/-- HOL4's encodings of datatypes and recursion. They define nothing else. -/
def internal : List String := ["update_TY_DEF", "update_ABSREP", "update_CONS_def", "tyvars_def_primitive",
  "axexts_of_upd_def_primitive", "conexts_of_upd_def_primitive"]

/-- Tactics by HOL4 name. -/
def syntaxProofs : List (String × String) := [
  -- `type` is nested in lists, so its induction and recursion need their own proofs.
  ("type_induction", "exact fun P h => type_induct h.1 fun n l k => h.2 l k n"),
  ("type_Axiom", "exact fun f₀ f₁ => ⟨typeFold f₀ f₁, fun _ => rfl, fun n l => congrArg (f₁ n l) (typesFold_eq f₀ f₁ l)⟩"),
  ("type_size_def", "exact ⟨fun _ => rfl, fun n l => congrArg (fun k => 1 + (nameSize n + k)) (typesSize_eq l)⟩"),
  ("term_size_def", "clauses"), ("update_size_def", "clauses"),
  ("domain_raw", "intro a
  rcases a with _ | ⟨_, _ | _⟩ <;> rfl"),
  ("codomain_raw", "intro a
  rcases a with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl"),
  ("domain_def", "clauses"), ("codomain_def", "clauses"), ("dest_var_def", "clauses"),
  ("welltyped_def", "clauses"), ("CLOSED_def", "clauses"), ("ACONV_def", "clauses"), ("INST_def", "clauses"),
  ("alpha_lt_def", "clauses"), ("hypset_ok_def", "clauses"), ("VFREE_IN_def", "clauses"), ("sizeof_def", "clauses"),
  ("types_of_upd_def", "clauses"), ("axexts_of_upd_def", "clauses"),
  ("typeof_def", "names
  clauses"), ("equation_def", "names
  clauses"), ("init_ctxt_def", "names
  rfl"),
  -- Typing and alpha equivalence.
  ("has_type_rules", "names
  exact ⟨fun _ _ => .var, fun _ _ => .const, fun _ _ _ _ h => .comb h.1 h.2, fun _ _ _ _ h => .abs h⟩"),
  ("has_type_ind", "names
  intro P h t a k
  induction k with
  | var => exact h.1 _ _
  | const => exact h.2.1 _ _
  | comb _ _ i j => exact h.2.2.1 _ _ _ _ ⟨i, j⟩
  | abs _ i => exact h.2.2.2 _ _ _ _ i"),
  ("has_type_strongind", "names
  intro P h t a k
  induction k with
  | var => exact h.1 _ _
  | const => exact h.2.1 _ _
  | comb f x i j => exact h.2.2.1 _ _ _ _ ⟨f, i, x, j⟩
  | abs k i => exact h.2.2.2 _ _ _ _ ⟨k, i⟩"),
  ("has_type_cases", "names
  intro t a
  apply propext
  constructor
  · intro h
    cases h with
    | var => exact .inl ⟨_, rfl⟩
    | const => exact .inr (.inl ⟨_, rfl⟩)
    | comb f x => exact .inr (.inr (.inl ⟨_, _, _, rfl, f, x⟩))
    | abs h => exact .inr (.inr (.inr ⟨_, _, _, _, rfl, rfl, h⟩))
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl, f, x⟩ | ⟨_, _, _, _, rfl, rfl, h⟩)
    · exact .var
    · exact .const
    · exact .comb f x
    · exact .abs h"),
  ("RACONV_rules", "exact ⟨fun _ _ _ _ _ h => .var ((alphaPair_eq _ _ _).mp h), fun _ _ _ => .const,
    fun _ _ _ _ _ h => .comb h.1 h.2, fun _ _ _ _ _ h => .abs h.1 h.2⟩"),
  ("RACONV_ind", "intro P h e p k
  obtain ⟨s, t⟩ := p
  replace k : Raconv e s t := k
  induction k with
  | var k => exact h.1 _ _ _ _ _ ((alphaPair_eq _ _ _).mpr k)
  | const => exact h.2.1 _ _ _
  | comb _ _ i j => exact h.2.2.1 _ _ _ _ _ ⟨i, j⟩
  | abs k _ i => exact h.2.2.2 _ _ _ _ _ ⟨k, i⟩"),
  ("RACONV_strongind", "intro P h e p k
  obtain ⟨s, t⟩ := p
  replace k : Raconv e s t := k
  induction k with
  | var k => exact h.1 _ _ _ _ _ ((alphaPair_eq _ _ _).mpr k)
  | const => exact h.2.1 _ _ _
  | comb f x i j => exact h.2.2.1 _ _ _ _ _ ⟨f, i, x, j⟩
  | abs k t i => exact h.2.2.2 _ _ _ _ _ ⟨k, t, i⟩"),
  ("RACONV_cases", "intro e p
  obtain ⟨s, t⟩ := p
  apply propext
  constructor
  · intro h
    replace h : Raconv e s t := h
    cases h with
    | var h => exact .inl ⟨_, _, _, _, rfl, (alphaPair_eq _ _ _).mpr h⟩
    | const => exact .inr (.inl ⟨_, _, rfl⟩)
    | comb f x => exact .inr (.inr (.inl ⟨_, _, _, _, rfl, f, x⟩))
    | abs k h => exact .inr (.inr (.inr ⟨_, _, _, _, rfl, k, h⟩))
  · rintro (⟨_, _, _, _, k, h⟩ | ⟨_, _, k⟩ | ⟨_, _, _, _, k, f, x⟩ | ⟨_, _, _, _, k, h, i⟩) <;> cases k
    · exact .var ((alphaPair_eq _ _ _).mp h)
    · exact .const
    · exact .comb f x
    · exact .abs h i"),
  -- Orders and hypothesis lists.
  ("type_lt_rules", "exact ⟨fun _ _ => typeLt_var.mpr, fun _ _ _ => rfl, fun _ _ _ _ => typeLt_app.mpr⟩"),
  ("type_lt_ind", "exact fun P h => typeLt_ind h.1 (fun _ _ _ => h.2.1 _ _ _) fun _ _ _ _ => h.2.2 _ _ _ _"),
  ("type_lt_strongind", "intro P h a b k
  exact (typeLt_ind (P := fun a b => typeLt a b ∧ P a b) (fun _ _ l => ⟨typeLt_var.mpr l, h.1 _ _ l⟩)
    (fun _ _ _ => ⟨rfl, h.2.1 _ _ _⟩) (fun _ _ _ _ l => ⟨typeLt_app.mpr
      (lex_mono (fun _ _ => id) (llex_mono fun _ _ => And.left) _ _ l), h.2.2 _ _ _ _ l⟩) a b k).2"),
  ("type_lt_cases", "intro a b
  cases a <;> cases b <;> simp [typeLt_var, typeLt_app, and_assoc]
  · rfl
  · exact nofun"),
  ("term_lt_rules", "exact ⟨fun _ _ _ _ h => (termLt_cases _ _).mpr h, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ h => (termLt_cases _ _).mpr h, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ h => (termLt_cases _ _).mpr h, fun _ _ _ _ => rfl, fun _ _ _ _ h => (termLt_cases _ _).mpr h⟩"),
  ("term_lt_ind", "exact fun P h => termLt_ind fun s t k => termStep_rules h s t (termStep_mono (fun _ _ => And.right) s t k)"),
  ("term_lt_strongind", "exact fun P h => termLt_ind (termStep_rules h)"),
  ("term_lt_cases", "intro s t
  rw [termLt_cases]
  cases s <;> cases t <;> simp [termStep, and_assoc]"),
  ("TYPE_CMP_def", "exact ordering_of compareType_eq"),
  ("TERM_CMP_def", "exact ordering_of compareTerm_eq"),
  ("ORDAV_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ _ => ordav_cons _ _ _ _ _⟩"),
  ("ORDAV_ind", "intro P h e
  induction e with
  | nil => exact h.1
  | cons p e ih => exact fun s t => h.2 _ _ _ _ _ fun _ => ih s t"),
  ("ORDA_def", "intro t s e
  cases s <;> cases t <;> simp [pairCase, termCase, letIn, orda, ordav, compareTerm, next_cond]"),
  ("ORDA_ind", "intro P h
  have main : ∀ s e t, P e s t := by
    intro s
    induction s with
    | var | const =>
      intro e t
      apply h
      refine ⟨?_, ?_, ?_⟩
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
      · rintro _ _ _ _ _ _ ⟨k, rfl, rfl⟩
        cases k
    | comb | abs =>
      rename_i i j
      intro e t
      apply h
      refine ⟨?_, ?_, ?_⟩
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
        try exact j _ _
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
        try exact j _ _
      · rintro _ _ _ _ _ _ ⟨k, rfl, rfl⟩
        cases k
        try exact i _ _
  exact fun e s t => main s e t"),
  ("TERM_UNION_def", "intro t s
  rcases s with _ | ⟨a, s⟩
  · exact union_nil_left _
  · rcases t with _ | ⟨b, t⟩
    · exact union_nil_right _ _
    · exact union_cons _ _ _ _"),
  ("TERM_UNION_ind", "intro P h s
  induction s with
  | nil =>
    intro t
    apply h
    refine ⟨?_, ?_, ?_⟩ <;>
    · rintro _ _ _ _ _ _ _ ⟨k, rfl, _⟩
      cases k
  | cons a s ih =>
    intro t
    induction t with
    | nil =>
      apply h
      refine ⟨?_, ?_, ?_⟩ <;>
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
    | cons b t jh =>
      apply h
      refine ⟨?_, ?_, ?_⟩
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
        exact jh
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
        exact ih _
      · rintro _ _ _ _ _ _ _ ⟨k, rfl, rfl, _⟩
        cases k
        exact ih _"),
  ("TERM_REMOVE_def", "intro x l
  cases l with
  | nil => simp [remove, removeOne, listCase]
  | cons => exact remove_cons _ _ _"),
  ("TERM_REMOVE_ind", "intro P h x l
  induction l with
  | nil =>
    apply h
    rintro _ _ _ ⟨k, _⟩
    cases k
  | cons _ _ ih =>
    apply h
    rintro _ _ _ ⟨k, _⟩
    cases k
    exact ih"),
  ("TERM_IMAGE_def", "intro l f
  cases l <;> rfl"),
  ("TERM_IMAGE_ind", "intro P h f l
  induction l with
  | nil =>
    apply h
    intro _ _ k
    cases k
  | cons _ _ ih =>
    apply h
    intro _ _ k
    cases k
    exact ih"),
  -- Names and substitution.
  ("VFREE_IN_FINITE", "exact freeFinite"),
  ("VFREE_IN_FINITE_ALT", "exact freeNamesFinite"),
  ("PRIMED_NAME_EXISTS", "exact ⟨primes _v2 _v0 _v1, (primes_spec _v2 _v0 _v1).1 ▸ variantFresh _ _ _⟩"),
  ("VARIANT_PRIMES_def", "exact fun t x a => ⟨(primes_spec t x a).1 ▸ variantFresh _ _ _, (primes_spec t x a).2⟩"),
  ("VARIANT_def", "exact fun t x a => (primes_spec t x a).1"),
  ("VARIANT_THM", "exact fun _ _ _ => variantFresh _ _ _"),
  ("TYPE_SUBST_def", "exact ⟨fun _ _ => substVar_eq _ _, fun _ _ _ => congrArg _ (typeSubstListMap _ _)⟩"),
  ("TYPE_SUBST_ind", "exact fun P h i => type_induct (h.1 i) (h.2 i)"),
  ("VSUBST_def", "exact ⟨fun _ _ _ => lookup_eq _ _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, vsubst_abs⟩"),
  ("SIZEOF_VSUBST", "exact fun t i h => renamingSize t fun p m => h p.1 p.2 m"),
  ("sizeof_positive", "intro t
  show 0 < sizeOfTerm t
  cases t <;> simp only [sizeOfTerm] <;> omega"),
  ("INST_CORE_def", "refine ⟨fun n i a e => ?_, fun n i a e => ?_, fun i x f e => instCore_comb e i f x, fun v i t e => instCore_abs e i v t⟩
  · show instCore i e (.var n a) = _
    rw [instCore]
    simp only [instVar, Matches, lookup_eq, letIn, cond, after]
    congr
  · show instCore i e (.const n a) = _
    rw [instCore]"),
  ("INST_CORE_ind", "intro P h
  refine instCore_induct h.1 h.2.1 (fun _ _ _ _ x f => h.2.2.1 _ _ _ _ ⟨fun _ _ => x, f⟩) ?_
  intro e i v t r k
  apply h.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, rfl, _, _⟩
    exact r _ _ _ _
  · exact fun _ _ _ _ _ _ _ _ => k _
  · exact fun _ _ _ _ _ _ => k _"),
  ("tyvars_def", "exact ⟨fun _ => rfl, fun _ => tyvarsList_eq⟩"),
  ("tyvars_ind", "exact fun P h => type_induct h.1 h.2"),
  ("tvars_def", "exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => namesUnion_eq _ _, fun _ _ => namesUnion_eq _ _⟩"),
  -- Signatures, theories and contexts.
  ("type_ok_def", "refine ⟨fun _ _ => eq_true .var, fun m n l => propext ⟨?_, fun h => .app ((flookup_eq _ _ _).mp h.1) h.2⟩⟩
  intro h
  cases h with
  | app k h => exact ⟨(flookup_eq _ _ _).mpr k, h⟩"),
  ("type_ok_ind", "exact fun P h i => type_induct (h.1 i) (h.2 i)"),
  ("term_ok_def", "refine ⟨fun _ _ _ => propext ⟨?_, .var⟩, fun _ _ _ => propext ⟨?_, fun ⟨_, k, a, i⟩ => .const ((flookup_eq _ _ _).mp k) a i⟩,
    fun _ _ _ => propext ⟨?_, fun h => .comb h.1 h.2.1 h.2.2⟩, fun _ _ _ => propext ⟨?_, ?_⟩⟩
  · intro h
    cases h
    assumption
  · intro h
    cases h with
    | const k a i => exact ⟨_, (flookup_eq _ _ _).mpr k, a, i⟩
  · intro h
    cases h with
    | comb f x w => exact ⟨f, x, w⟩
  · intro h
    cases h with
    | abs a t => exact ⟨_, _, rfl, a, t⟩
  · rintro ⟨_, _, rfl, a, t⟩
    exact .abs a t"),
  ("is_std_sig_def", "names
  intro s
  simp only [flookup_eq]
  rfl"),
  ("theory_ok_def", "names
  exact fun _ => propext ⟨fun h => ⟨fun _ ⟨_, k⟩ => h.1 _ _ k, h.2⟩, fun h => ⟨fun _ _ k => h.1 _ ⟨_, k⟩, h.2⟩⟩"),
  ("consts_of_upd_def", "names
  refine ⟨fun _ _ => rfl, fun n p a r => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  simp only [constsOfUpd, absType_eq, letIn]"),
  ("conexts_of_upd_def", "names
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  simp only [conextsOfUpd, absType_eq, letIn]"),
  ("axexts_of_upd_ind", "intro P h u
  cases u
  · exact h.2.1 _ _
  · exact h.2.2.1 _ _ _ _
  · exact h.2.2.2.1 _ _
  · exact h.2.2.2.2 _ _
  · exact h.1 _"),
  ("conexts_of_upd_ind", "intro P h u
  cases u
  · exact h.1 _ _
  · exact h.2.1 _ _ _ _
  · exact h.2.2.1 _ _
  · exact h.2.2.2.1 _ _
  · exact h.2.2.2.2 _"),
  -- Derivability.
  ("proves_ABS", "exact fun _ _ _ _ _ _ h => .abs h.1 h.2.1 h.2.2"),
  ("proves_ASSUME", "names
  exact fun _ _ h => .assume h.1 h.2.1 h.2.2"),
  ("proves_BETA", "exact fun _ _ _ _ h => .beta h.1 h.2.1 h.2.2"),
  ("proves_DEDUCT_ANTISYM", "exact fun _ _ _ _ _ h => .deductAntisym h.1 h.2"),
  ("proves_EQ_MP", "exact fun _ _ _ _ _ _ h => .eqMp h.1 h.2.1 h.2.2"),
  ("proves_INST", "exact fun _ _ _ _ h => .inst h.1 h.2"),
  ("proves_INST_TYPE", "exact fun _ _ _ _ h => .instType h.1 h.2"),
  ("proves_MK_COMB", "exact fun _ _ _ _ _ _ _ h => .mkComb h.1 h.2.1 h.2.2"),
  ("proves_REFL", "exact fun _ _ h => .refl h.1 h.2"),
  ("proves_axioms", "exact fun _ _ h => .axioms h.1 h.2"),
  ("proves_rules", "names
  exact ⟨fun _ _ _ _ _ _ h => .abs h.1 h.2.1 h.2.2, fun _ _ h => .assume h.1 h.2.1 h.2.2,
    fun _ _ _ _ h => .beta h.1 h.2.1 h.2.2, fun _ _ _ _ _ h => .deductAntisym h.1 h.2,
    fun _ _ _ _ _ _ h => .eqMp h.1 h.2.1 h.2.2, fun _ _ _ _ h => .inst h.1 h.2, fun _ _ _ _ h => .instType h.1 h.2,
    fun _ _ _ _ _ _ _ h => .mkComb h.1 h.2.1 h.2.2, fun _ _ h => .refl h.1 h.2, fun _ _ h => .axioms h.1 h.2⟩"),
  ("proves_ind", "names
  intro P h j c k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  induction k with
  | abs f t _ i => exact h1 _ _ _ _ _ _ ⟨f, t, i⟩
  | assume a b c => exact h2 _ _ ⟨a, b, c⟩
  | beta a b c => exact h3 _ _ _ _ ⟨a, b, c⟩
  | deductAntisym _ _ i j => exact h4 _ _ _ _ _ ⟨i, j⟩
  | eqMp _ _ a i j => exact h5 _ _ _ _ _ _ ⟨i, j, a⟩
  | inst a _ i => exact h6 _ _ _ _ ⟨a, i⟩
  | instType a _ i => exact h7 _ _ _ _ ⟨a, i⟩
  | mkComb _ _ w i j => exact h8 _ _ _ _ _ _ _ ⟨i, j, w⟩
  | refl a b => exact h9 _ _ ⟨a, b⟩
  | axioms a b => exact h10 _ _ ⟨a, b⟩"),
  ("proves_strongind", "names
  intro P h j c k
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  induction k with
  | abs f t p i => exact h1 _ _ _ _ _ _ ⟨f, t, p, i⟩
  | assume a b c => exact h2 _ _ ⟨a, b, c⟩
  | beta a b c => exact h3 _ _ _ _ ⟨a, b, c⟩
  | deductAntisym p q i j => exact h4 _ _ _ _ _ ⟨p, i, q, j⟩
  | eqMp p q a i j => exact h5 _ _ _ _ _ _ ⟨p, i, q, j, a⟩
  | inst a p i => exact h6 _ _ _ _ ⟨a, p, i⟩
  | instType a p i => exact h7 _ _ _ _ ⟨a, p, i⟩
  | mkComb p q w i j => exact h8 _ _ _ _ _ _ _ ⟨p, i, q, j, w⟩
  | refl a b => exact h9 _ _ ⟨a, b⟩
  | axioms a b => exact h10 _ _ ⟨a, b⟩"),
  ("proves_cases", "names
  intro j c
  apply propext
  constructor
  · intro k
    cases k with
    | abs f t p => exact .inl ⟨_, _, _, _, _, _, rfl, rfl, f, t, p⟩
    | assume a b c => exact .inr (.inl ⟨_, rfl, a, b, c⟩)
    | beta a b c => exact .inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, a, b, c⟩))
    | deductAntisym p q => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, rfl, p, q⟩)))
    | eqMp p q a => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl, p, q, a⟩))))
    | inst a p => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, a, p⟩)))))
    | instType a p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, a, p⟩))))))
    | mkComb p q w =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, p, q, w⟩)))))))
    | refl a b => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, a, b⟩))))))))
    | axioms a b => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl, a, b⟩))))))))
  · rintro (⟨_, _, _, _, _, _, rfl, rfl, a, b, c⟩ | ⟨_, rfl, a, b, c⟩ | ⟨_, _, _, _, rfl, rfl, a, b, c⟩ |
      ⟨_, _, _, _, _, rfl, rfl, a, b⟩ | ⟨_, _, _, _, _, rfl, a, b, c⟩ | ⟨_, _, _, _, rfl, rfl, a, b⟩ |
      ⟨_, _, _, _, rfl, rfl, a, b⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, a, b, c⟩ | ⟨_, _, rfl, rfl, a, b⟩ | ⟨_, rfl, a, b⟩)
    · exact .abs a b c
    · exact .assume a b c
    · exact .beta a b c
    · exact .deductAntisym a b
    · exact .eqMp a b c
    · exact .inst a b
    · exact .instType a b
    · exact .mkComb a b c
    · exact .refl a b
    · exact .axioms a b"),
  -- Context updates.
  ("updates_rules", "names
  simp only [← fresh_iff]
  exact ⟨fun _ _ h => .newAxiom h.1 h.2, fun _ _ _ h => .newConst h.1 h.2,
    fun _ _ _ h => .constSpec h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2, fun _ _ _ h => .newType h,
    fun _ _ _ _ _ _ h => .typeDefn h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩"),
  ("updates_ind", updatesInduction), ("updates_strongind", updatesInduction),
  ("updates_cases", "names
  simp only [← fresh_iff]
  intro u c
  apply propext
  constructor
  · intro k
    cases k with
    | newAxiom a b => exact .inl ⟨_, rfl, a, b⟩
    | newConst a b => exact .inr (.inl ⟨_, _, rfl, a, b⟩)
    | constSpec a b c d e => exact .inr (.inr (.inl ⟨_, _, rfl, a, b, c, d, e⟩))
    | newType a => exact .inr (.inr (.inr (.inl ⟨_, _, rfl, a⟩)))
    | typeDefn a b c d e f => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl, a, b, c, d, e, f⟩)))
  · rintro (⟨_, rfl, a, b⟩ | ⟨_, _, rfl, a, b⟩ | ⟨_, _, rfl, a, b, c, d, e⟩ | ⟨_, _, rfl, a⟩ |
      ⟨_, _, _, _, _, rfl, a, b, c, d, e, f⟩)
    · exact .newAxiom a b
    · exact .newConst a b
    · exact .constSpec a b c d e
    · exact .newType a
    · exact .typeDefn a b c d e f"),
  ("extends_def", "exact extends_eq")]
where
  updatesInduction := "names
  simp only [← fresh_iff]
  intro P h u c k
  cases k with
  | newAxiom a b => exact h.1 _ _ ⟨a, b⟩
  | newConst a b => exact h.2.1 _ _ _ ⟨a, b⟩
  | constSpec a b c d e => exact h.2.2.1 _ _ _ ⟨a, b, c, d, e⟩
  | newType a => exact h.2.2.2.1 _ _ _ a
  | typeDefn a b c d e f => exact h.2.2.2.2 _ _ _ _ _ _ ⟨a, b, c, d, e, f⟩"

/-- Facts that fix the remaining constants of holSyntax. -/
def syntaxConstructors : List (String × String) := constructors ++ [
  ("HOL4.holSyntax.Tyvar", "type_11"), ("HOL4.holSyntax.Tyapp", "type_11"), ("HOL4.holSyntax.Var", "term_11"),
  ("HOL4.holSyntax.Const", "term_11"), ("HOL4.holSyntax.Comb", "term_11"), ("HOL4.holSyntax.Abs", "term_11"),
  ("HOL4.holSyntax.ConstSpec", "update_11"), ("HOL4.holSyntax.TypeDefn", "update_11"),
  ("HOL4.holSyntax.NewType", "update_11"), ("HOL4.holSyntax.NewConst", "update_11"),
  ("HOL4.holSyntax.NewAxiom", "update_11"), ("HOL4.holSyntax.VARIANT_PRIMES", "VARIANT_PRIMES_def"),
  ("HOL4.holSyntaxLib.Clash", "holSyntaxLib_result_11"), ("HOL4.holSyntaxLib.Result", "holSyntaxLib_result_11")]

namespace Syntax
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  ofExcept (Statements.checkDefined T [library, definitions] syntaxConstructors ["=", "HOL4.min.==>"])
  Statements.proveAll definitions T (syntaxProofs ++ datatypes.flatMap Datatype.proofs) internal
end Syntax

end Hol2Lean.Candle.Faithful
