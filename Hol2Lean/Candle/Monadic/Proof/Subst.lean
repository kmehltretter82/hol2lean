import Hol2Lean.Candle.Monadic.Proof.Yields

/- The kernel's vsubst avoids copying unchanged terms, and collects the names
   to avoid from the free variables instead of the substituted body. Both
   shortcuts give exactly VSUBST. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type h_typeof h_VSUBST h_VFREE_IN h_has_type h_term_CASE h_TERM_IMAGE h_TERM_UNION)

theorem revTerm {α : Type _} [Nonempty α] (x : H_term) : ∀ (i : List (α × H_term)) d,
    h_rev_assocd_term x i d = revAssocd x i d
  | [], d => by rw [Monadic.Facts.rev_assocd_term_def α]; rfl
  | (_,_)::i, d => by
    rw [Monadic.Facts.rev_assocd_term_def α]
    simp only [listCase, pairCase, termEq, revTerm x i d]
    rfl

theorem inFilter {α : Type _} {p : α → Prop} {l : List α} {x} : x ∈ filter p l ↔ x ∈ l ∧ p x := by
  simp [filter]

noncomputable abbrev image (i : Env) (t : H_term) := revAssocd t i t

noncomputable abbrev dropVar (v : H_term) (i : Env) := filter (uncurry fun _ y => ¬y = v) i

theorem dropSelf (v : H_term) (d) : ∀ i : Env, revAssocd v (dropVar v i) d = d
  | [] => rfl
  | (x,y)::i => by
    have ih := dropSelf v d i
    by_cases h : y = v <;> simp_all [dropVar, filter, uncurry, revAssocd]

theorem dropOther {v w : H_term} (ne : w ≠ v) (d) :
    ∀ i : Env, revAssocd w (dropVar v i) d = revAssocd w i d
  | [] => rfl
  | (x,y)::i => by
    have ih := dropOther ne d i
    by_cases h : y = v
    · have : y ≠ w := fun e => ne (e.symm.trans h)
      simp_all [dropVar, filter, uncurry, revAssocd]
    · simp_all [dropVar, filter, uncurry, revAssocd]

theorem revMem {α β} (x : β) (d : α) : ∀ i : List (α × β),
    (revAssocd x i d,x) ∈ i ∨ revAssocd x i d = d
  | [] => .inr rfl
  | (u,y)::i => by
    by_cases h : y = x
    · exact .inl (by simp [revAssocd, h])
    · rcases revMem x d i with m | e
      · exact .inl (by simpa [revAssocd, h] using .inr m)
      · exact .inr (by simpa [revAssocd, h] using e)

/-- Binders are variables. This is all we need to know about the term. -/
def Bound : H_term → Prop
  | .Var .. | .Const .. => True
  | .Comb f x => Bound f ∧ Bound x
  | .Abs v b => (∃ n a, v = H_term.Var n a) ∧ Bound b

theorem boundTerm {c} : ∀ {t}, h_TERM c t → Bound t
  | .Var .., _ | .Const .., _ => trivial
  | .Comb _ _, h => ⟨boundTerm h.1,boundTerm h.2.1⟩
  | .Abs _ _, h =>
    let ⟨n,a,e,_,ok⟩ := absParts h
    ⟨⟨n,a,e⟩,boundTerm ok⟩

abbrev Captures (v b : H_term) (i : Env) :=
  existsIn (uncurry fun x y => h_VFREE_IN v x ∧ h_VFREE_IN y b) i

/-- The two cases of substitution below a binder, and the property that the
    chosen name has in the second case. -/
theorem underAbs (i : Env) (n a) (b : H_term) :
    let v := H_term.Var n a
    let j := dropVar v i
    (¬Captures v b j ∧ h_VSUBST i (.Abs v b) = .Abs v (h_VSUBST j b)) ∨
    ∃ m, (Captures v b j ∧ m = Synth.h_VARIANT (h_VSUBST j b) n.bytes a ∧
      ¬h_VFREE_IN (.Var m a) (h_VSUBST j b)) ∧
      h_VSUBST i (.Abs v b) = .Abs (.Var m a) (h_VSUBST ((.Var m a,v)::j) b) := by
  intro v j
  rw [Synth.Syntax.VSUBST_def.2.2.2]
  by_cases h : Captures v b j
  · refine .inr ⟨_,⟨h,rfl,(Synth.firstFresh _ _ _).1⟩,?_⟩
    simp only [letIn]
    rw [cond, ite_eq_left h]
    rfl
  · refine .inl ⟨h,?_⟩
    simp only [letIn]
    rw [cond, ite_eq_right h]

def Hits (i : Env) (t w : H_term) :=
  ∃ x a, h_VFREE_IN (.Var x a) t ∧ h_VFREE_IN w (image i (.Var x a))

/-- A variable is free in the result exactly when it is free in the image of
    some free variable of the input. -/
theorem freeSubst (y c) : ∀ t, Bound t → ∀ i,
    (h_VFREE_IN (.Var y c) (h_VSUBST i t) ↔ Hits i t (.Var y c))
  | .Var x a, _, i =>
    ⟨fun h => ⟨x,a,rfl,h⟩,fun ⟨_,_,e,h⟩ => by
      have e : H_term.Var x a = _ := e
      rw [← e] at h; exact h⟩
  | .Const .., _, _ => ⟨(fun h => nomatch h),fun ⟨_,_,h,_⟩ => nomatch h⟩
  | .Comb f x, h, i =>
    ⟨fun k => k.elim
      (fun k => let ⟨n,a,l,r⟩ := (freeSubst y c f h.1 i).mp k; ⟨n,a,.inl l,r⟩)
      (fun k => let ⟨n,a,l,r⟩ := (freeSubst y c x h.2 i).mp k; ⟨n,a,.inr l,r⟩),
     fun ⟨n,a,l,r⟩ => l.elim
      (fun l => .inl ((freeSubst y c f h.1 i).mpr ⟨n,a,l,r⟩))
      (fun l => .inr ((freeSubst y c x h.2 i).mpr ⟨n,a,l,r⟩))⟩
  | .Abs _ b, ⟨⟨n,a,rfl⟩,hb⟩, i => by
    have ih := freeSubst y c b hb
    rcases underAbs i n a b with ⟨safe,e⟩ | ⟨m,⟨_,_,fresh⟩,e⟩ <;> rw [e]
    · refine ⟨fun ⟨ne,h⟩ => ?_,fun ⟨x,d,⟨ne,f⟩,h⟩ => ⟨fun same => ?_,?_⟩⟩
      · obtain ⟨x,d,f,h⟩ := (ih _).mp h
        by_cases same : H_term.Var x d = .Var n a
        · rw [same, image, dropSelf] at h
          exact absurd (show H_term.Var n a = .Var y c from h) ne
        · exact ⟨x,d,⟨Ne.symm same,f⟩,by rwa [image, dropOther same] at h⟩
      · have ne : H_term.Var x d ≠ .Var n a := Ne.symm ne
        rw [← same, image] at h
        rcases revMem (.Var x d) (.Var x d) i with m | z
        · exact safe ⟨_,inFilter.mpr ⟨m,ne⟩,h,f⟩
        · rw [z] at h
          exact ne h
      · exact (ih _).mpr ⟨x,d,f,by rwa [image, dropOther (Ne.symm ne)]⟩
    · have hit (i : Env) (z : H_term) : image ((z,.Var n a)::i) (.Var n a) = z := ite_eq_left rfl
      have miss {x d} (i : Env) (z : H_term) (ne : H_term.Var x d ≠ .Var n a) :
          image ((z,.Var n a)::dropVar (.Var n a) i) (.Var x d) = image i (.Var x d) :=
        (ite_eq_right (Ne.symm ne)).trans (dropOther ne _ i)
      refine ⟨fun ⟨ne,h⟩ => ?_,fun ⟨x,d,⟨ne,f⟩,h⟩ => ⟨fun same => ?_,?_⟩⟩
      · obtain ⟨x,d,f,h⟩ := (ih _).mp h
        by_cases same : H_term.Var x d = .Var n a
        · rw [same, hit] at h
          exact absurd (show H_term.Var m a = .Var y c from h) ne
        · exact ⟨x,d,⟨Ne.symm same,f⟩,by rwa [miss _ _ same] at h⟩
      · refine fresh ((freeSubst m a b hb _).mpr ⟨x,d,f,?_⟩)
        rw [image, dropOther (Ne.symm ne), same]
        exact h
      · exact (ih _).mpr ⟨x,d,f,by rwa [miss _ _ (Ne.symm ne)]⟩

theorem emptySubst : ∀ t, Bound t → h_VSUBST [] t = t
  | .Var .., _ | .Const .., _ => rfl
  | .Comb f x, h => by rw [Synth.Syntax.VSUBST_def.2.2.1, emptySubst f h.1, emptySubst x h.2]
  | .Abs _ b, ⟨⟨n,a,rfl⟩,h⟩ => by
    rcases underAbs [] n a b with ⟨_,e⟩ | ⟨_,⟨⟨_,m,_⟩,_⟩,_⟩
    · exact e.trans (congrArg _ (emptySubst b h))
    · exact nomatch m

theorem memUnion {α : Type _} (x : α) (r : List α) : ∀ l, x ∈ listUnion l r ↔ x ∈ l ∨ x ∈ r
  | [] => ⟨.inr,fun h => h.elim nofun id⟩
  | y::l => by
    have ih := memUnion x r l
    change x ∈ listInsert y (listUnion l r) ↔ _
    by_cases h : y ∈ listUnion l r
    · rw [listInsert, ite_eq_left h, ih, List.mem_cons]
      exact ⟨fun k => k.elim (.inl ∘ .inr) .inr,fun k => k.elim
        (fun k => k.elim (fun e => ih.mp (e ▸ h)) .inl) .inr⟩
    · rw [listInsert, ite_eq_right h, List.mem_cons, ih, List.mem_cons, or_assoc]

theorem memFrees : ∀ t x, x ∈ h_frees t ↔ ∃ n a, x = H_term.Var n a ∧ h_VFREE_IN (.Var n a) t
  | .Var n a, x => by
    rw [h_frees]
    exact ⟨fun h => ⟨n,a,List.mem_singleton.mp h,rfl⟩,
      fun ⟨_,_,e,h⟩ => List.mem_singleton.mpr (e.trans (show H_term.Var n a = _ from h).symm)⟩
  | .Const .., x => by rw [h_frees]; exact ⟨nofun,fun ⟨_,_,_,h⟩ => nomatch h⟩
  | .Comb f y, x => by
    rw [h_frees]
    simp only [Monadic.Facts.term_list_union_thm, memUnion, memFrees f, memFrees y]
    constructor
    · rintro (⟨n,a,e,h⟩ | ⟨n,a,e,h⟩)
      · exact ⟨n,a,e,.inl h⟩
      · exact ⟨n,a,e,.inr h⟩
    · rintro ⟨n,a,e,h | h⟩
      · exact .inl ⟨n,a,e,h⟩
      · exact .inr ⟨n,a,e,h⟩
  | .Abs v b, x => by
    rw [h_frees]
    simp only [Monadic.Facts.term_list_subtract_thm]
    constructor
    · intro h
      obtain ⟨m,no⟩ := inFilter.mp h
      obtain ⟨n,a,rfl,f⟩ := (memFrees b _).mp m
      exact ⟨n,a,rfl,fun e => no (List.mem_singleton.mpr e.symm),f⟩
    · rintro ⟨n,a,rfl,ne,h⟩
      exact inFilter.mpr ⟨(memFrees b _).mpr ⟨n,a,rfl,h⟩,fun m => ne (List.mem_singleton.mp m).symm⟩

/-- The renaming loop stops at the first unused primed name. -/
theorem variantFirst (avoid : List H_term) (a) : ∀ n (x : MLString),
    (∀ j < n, existsIn (h_vfree_in (.Var (.implode (x.bytes ++ genlist (const 39) j)) a)) avoid) →
    ¬existsIn (h_vfree_in (.Var (.implode (x.bytes ++ genlist (const 39) n)) a)) avoid →
    h_variant avoid (.Var x a) = .Var (.implode (x.bytes ++ genlist (const 39) n)) a
  | 0, x, _, free => by
    have e : (MLString.implode (x.bytes ++ genlist (const 39) 0)) = x :=
      congrArg MLString.implode (List.append_nil _)
    rw [e] at free ⊢
    rw [h_variant, cond, ite_eq_right free]
  | n+1, x, taken, free => by
    have e : (MLString.implode (x.bytes ++ genlist (const 39) 0)) = x :=
      congrArg MLString.implode (List.append_nil _)
    have here := taken 0 (Nat.zero_lt_succ n)
    rw [e] at here
    let y := strcat x (.implode [39])
    have shift (j) : y.bytes ++ genlist (const 39) j = x.bytes ++ genlist (const 39) (j+1) := by
      rw [genlist_const, genlist_const, List.replicate_succ]
      exact List.append_assoc ..
    have ih := variantFirst avoid a n y
      (fun j h => by rw [shift]; exact taken (j+1) (Nat.succ_lt_succ h)) (by rw [shift]; exact free)
    rw [shift] at ih
    rw [h_variant, cond, ite_eq_left here]
    exact ih

/-- Only the set of variables to avoid determines the chosen name. -/
theorem variantSame {avoid : List H_term} {t a} (same : ∀ m,
    existsIn (h_vfree_in (.Var m a)) avoid ↔ h_VFREE_IN (.Var m a) t) (n : MLString) :
    h_variant avoid (.Var n a) = .Var (Synth.h_VARIANT t n.bytes a) a :=
  have first := Synth.firstFresh t n.bytes a
  variantFirst _ a _ n (fun j h => (same _).mpr (first.2 j h)) fun h => first.1 ((same _).mp h)

theorem variantFrees (t : H_term) (n : MLString) (a) :
    h_variant (h_frees t) (.Var n a) = .Var (Synth.h_VARIANT t n.bytes a) a :=
  variantSame (fun m => ⟨fun ⟨x,hx,h⟩ => by
      obtain ⟨y,d,rfl,f⟩ := (memFrees t x).mp hx
      rw [freeInAll] at h
      exact (show H_term.Var y d = .Var m a from h) ▸ f,
    fun h => ⟨_,(memFrees t _).mpr ⟨m,a,rfl,h⟩,by rw [freeInAll]; rfl⟩⟩) n

/-- The kernel avoids the images of the free variables. These contain the
    same variables as the substituted body, so the same name is chosen. -/
theorem variantSubst (i : Env) (b : H_term) (ok : Bound b) (n : MLString) (a) :
    h_variant ((h_frees b).map fun t => h_rev_assocd_term t i t) (.Var n a) =
      .Var (Synth.h_VARIANT (h_VSUBST i b) n.bytes a) a := by
  refine variantSame (fun m => ?_) n
  rw [freeSubst m a b ok i]
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,d,rfl,f⟩ := (memFrees b x).mp hx
    rw [revTerm, freeInAll] at h
    exact ⟨y,d,f,h⟩
  · rintro ⟨y,d,f,h⟩
    refine ⟨_,List.mem_map.mpr ⟨_,(memFrees b _).mpr ⟨y,d,rfl,f⟩,rfl⟩,?_⟩
    rw [revTerm, freeInAll]
    exact h

/-- Returning the original term when nothing changed has no effect. -/
theorem shortcut {p : Prop} {a b : α} (h : p → a = b) : cond p a b = b := by
  by_cases k : p
  · rw [cond, ite_eq_left k]; exact h k
  · rw [cond, ite_eq_right k]

theorem substAux : ∀ t, Bound t → ∀ i, h_vsubst_aux i t = h_VSUBST i t
  | .Var .., _, i => by rw [Monadic.Facts.vsubst_aux_def]; exact revTerm _ _ _
  | .Const .., _, i => by rw [Monadic.Facts.vsubst_aux_def]; rfl
  | .Comb f x, h, i => by
    rw [Monadic.Facts.vsubst_aux_def]
    simp only [h_term_CASE, letIn, substAux f h.1, substAux x h.2]
    exact shortcut fun e => by rw [e.1, e.2]
  | .Abs _ b, ⟨⟨n,a,rfl⟩,ok⟩, i => by
    have isVar : ¬¬h_is_var (.Var n a) := by rw [h_is_var]; exact fun h => h trivial
    have drop : filter (uncurry fun _ x => ¬h_term_eq x (.Var n a)) i = dropVar (.Var n a) i := by
      simp only [termEq]
    rw [Monadic.Facts.vsubst_aux_def]
    simp only [h_term_CASE, letIn, drop, freeInAll]
    rw [cond, ite_eq_right isVar]
    have under := underAbs i n a b
    by_cases none : dropVar (.Var n a) i = []
    · rw [cond, ite_eq_left none]
      rcases under with ⟨_,e⟩ | ⟨_,⟨⟨_,m,_⟩,_⟩,_⟩
      · rw [e, none, emptySubst b ok]
      · rw [none] at m; exact nomatch m
    · rw [cond, ite_eq_right none]
      rcases under with ⟨safe,e⟩ | ⟨m,⟨cap,rfl,_⟩,e⟩
      · rw [cond, ite_eq_right safe, e, substAux b ok]
        exact shortcut fun h => by rw [h]
      · rw [cond, ite_eq_left cap, e, variantSubst _ b ok, substAux b ok]

theorem substTerm {c i t} (std : Synth.h_is_std_sig (sigOf c)) (good : GoodEnv (sigOf c) i)
    (ht : h_TERM c t) : h_TERM c (h_VSUBST i t) :=
  (readOk _ _).mpr (Eq.mpr (congrArg (TermOk (readSig (sigOf c))) (readVsubst ht i))
    (substTyped (readHas (typing std t ht).1) ((readOk _ _).mp ht) (goodEnv good)).1)

theorem allPairs {α} [Nonempty α] {s} {f : α → M H_hol_refs Prop H_hol_exn} {P : α → Prop} :
    ∀ l, (∀ x ∈ l, Yields s (f x) fun b => b → P x) → Yields s (h_forall f l) fun b => b → ∀ x ∈ l, P x
  | [], _ => by
    rw [Monadic.Facts.forall_def α H_hol_refs H_hol_exn]
    exact .ret fun _ _ h => nomatch h
  | x::l, h => by
    rw [Monadic.Facts.forall_def α H_hol_refs H_hol_exn]
    refine Yields.bind (h x List.mem_cons_self) fun b hb => Yields.choose (fun yes => ?_)
      fun _ => .ret False.elim
    exact (allPairs l fun y m => h y (.tail _ m)).mono fun _ k r y m =>
      (List.mem_cons.mp m).elim (fun e => e ▸ hb yes) (k r y)

abbrev Terms (c : Ctx) (i : Env) := every (uncurry fun x y => h_TERM c x ∧ h_TERM c y) i
abbrev Typings (i : Env) := every (uncurry fun t x => ∃ n a, x = H_term.Var n a ∧ h_has_type t a) i

theorem goodTypings {c i} (h : Terms c i) (ty : Typings i) : GoodEnv (sigOf c) i :=
  fun _ _ m => let ⟨n,a,e,k⟩ := ty _ m; ⟨n,a,e,k,(h _ m).1⟩

theorem substCorrect {c i t s} (hi : Terms c i) (ht : h_TERM c t) (hs : h_STATE c s) :
    Yields s (h_vsubst i t) fun u => h_TERM c u ∧ u = h_VSUBST i t ∧ Typings i := by
  have std := standardSig hs.2.1
  have ok := boundTerm ht
  rw [Monadic.Facts.vsubst_def]
  refine Yields.choose (fun e => ?_) fun _ => ?_
  · subst e
    exact .ret ⟨ht,(emptySubst t ok).symm,fun _ m => nomatch m⟩
  · refine Yields.bind (P := fun b => b → Typings i) (allPairs i fun (x,v) m => ?_) fun b hb =>
      Yields.choose (fun yes => .ret ?_) fun _ => .fail _
    · refine Yields.step (typeRun (hi _ m).1 hs) ?_
      cases v <;> try exact .fail _
      case Var n a =>
        refine Yields.step (a := (n,a)) (by rw [h_dest_var]; rfl) (.ret fun same => ⟨n,a,rfl,?_⟩)
        have same : h_typeof x = a := (typeEq _ _).mp same
        exact same ▸ (typing std x (hi _ m).1).1
    · rw [substAux t ok]
      exact ⟨substTerm std (goodTypings hi (hb yes)) ht,rfl,hb yes⟩

/-- Hypotheses are stored in order, so an unchanged list is again the merge
    of its images. -/
theorem imageStep {g : H_term → H_term} {x l} (ord : Ordered (x::l)) :
    cond (g x = x ∧ h_TERM_IMAGE g l = l) (x::l) (h_term_union [g x] (h_TERM_IMAGE g l)) =
      h_TERM_IMAGE g (x::l) := by
  rw [h_TERM_IMAGE, unionEq]
  refine shortcut fun e => ?_
  rw [e.1, e.2]
  cases l with
  | nil => exact (rightNil _).symm
  | cons y l => rw [mergeLT _ _ ((List.pairwise_cons.mp ord).1 y List.mem_cons_self), leftNil]

theorem imageYields {s} {f : H_term → M H_hol_refs H_term H_hol_exn} {g : H_term → H_term} :
    ∀ l, Ordered l → (∀ t ∈ l, Yields s (f t) (· = g t)) →
      Yields s (h_term_image f l) (· = h_TERM_IMAGE g l)
  | [], _, _ => by rw [h_term_image, h_TERM_IMAGE]; exact .ret rfl
  | x::l, ord, h => by
    rw [h_term_image, ← imageStep ord]
    refine Yields.bind (h x List.mem_cons_self) fun _ e => Yields.bind
      (imageYields l (List.pairwise_cons.mp ord).2 fun t m => h t (.tail _ m)) fun _ k => .ret ?_
    subst e k
    rfl

theorem instCorrect {c i t s} (hi : Terms c i) (p : h_THM c t) (hs : h_STATE c s) :
    Safe c s (h_INST i t) := by
  cases t with
  | Sequent l d =>
    have ht := theoremTerms c l d p
    rw [Monadic.Facts.INST_def]
    refine Yields.bind (imageYields l (orderedProof p) fun t m =>
      (substCorrect hi (ht.1 t m) hs).mono fun _ k => k.2.1) fun _ e =>
      Yields.bind (substCorrect hi ht.2 hs) fun _ k => .ret ?_
    obtain ⟨_,rfl,ty⟩ := k
    subst e
    exact Synth.Syntax.proves_INST d l i (theoryOf c) ⟨fun x y m => goodTypings hi ty x y m,p⟩

end Hol2Lean.Candle.Monadic.Proof
