import Hol2Lean.Candle.Monadic.Proof.TypeInst

/- The lookups, destructors and constructors of the kernel. Where possible
   we state the exact outcome of a run, since the type definition rule
   depends on several of these calls succeeding. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_typeof h_VFREE_IN h_has_type h_term_CASE h_type_CASE h_TYPE_SUBST
  h_equation)

section Lookup
variable {α β : Type _}

theorem lookupFirst (k : α) (v : β) : ∀ l, lookup l k = some v ↔ firstBinding l k v
  | [] => ⟨nofun,nofun⟩
  | (x,y)::l => by
    have ih := lookupFirst k v l
    by_cases h : x = k
    · subst h
      rw [lookup, ite_eq_left rfl]
      exact ⟨fun e => .inl ⟨rfl,(Option.some.inj e).symm⟩,
        fun e => e.elim (fun e => congrArg some e.2.symm) fun e => absurd rfl e.1⟩
    · rw [lookup, ite_eq_right h, ih]
      exact ⟨fun e => .inr ⟨Ne.symm h,e⟩,fun e => e.elim (fun e => absurd e.1.symm h) And.right⟩

theorem lookupMember {k : α} {v : β} : ∀ {l}, lookup l k = some v → (k,v) ∈ l
  | (x,y)::l, e => by
    by_cases h : x = k
    · rw [lookup, ite_eq_left h] at e
      cases e; cases h; exact List.mem_cons_self
    · rw [lookup, ite_eq_right h] at e
      exact .tail _ (lookupMember e)

theorem lookupNone {k : α} : ∀ {l : List (α × β)}, lookup l k = none ↔ k ∉ l.map Prod.fst
  | [] => ⟨nofun,fun _ => rfl⟩
  | (x,y)::l => by
    rw [List.map_cons, List.mem_cons, not_or]
    by_cases h : x = k
    · rw [lookup, ite_eq_left h]
      exact ⟨nofun,fun n => absurd h.symm n.1⟩
    · rw [lookup, ite_eq_right h, lookupNone]
      exact ⟨fun n => ⟨Ne.symm h,n⟩,And.right⟩

/-- The finite map of a declaration list is defined exactly on its names. -/
theorem domain (k : α) (l : List (α × β)) :
    holds k (fdom (alistToFmap l)) ↔ k ∈ l.map Prod.fst := by
  constructor
  · rintro ⟨v,h⟩
    exact List.mem_map.mpr ⟨_,lookupMember ((lookupFirst k v l).mpr h),rfl⟩
  · intro h
    cases e : lookup l k with
    | none => exact absurd h (lookupNone.mp e)
    | some v => exact ⟨v,(lookupFirst k v l).mp e⟩

theorem distinctLookup {k : α} {v : β} {l : List (α × β)} (nd : (l.map Prod.fst).Nodup)
    (m : (k,v) ∈ l) : lookup l k = some v := by
  induction l with
  | nil => exact nomatch m
  | cons p l ih =>
    have nd := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e | m
    · subst e; rw [lookup, ite_eq_left rfl]
    · rw [lookup, ite_eq_right (fun e => nd.1 (List.mem_map.mpr ⟨_,m,e.symm⟩))]
      exact ih nd.2 m

end Lookup

section Runs
variable {α β : Type _} {s : H_hol_refs}

theorem assocRun [Nonempty α] (k : MLString) (s) : ∀ l : List (MLString × α),
    (∃ v, lookup l k = some v ∧ h_assoc k l s = (.success v,s)) ∨
    (lookup l k = none ∧ h_assoc k l s = (.failure (.Failure (lit "not in list")),s))
  | [] => .inr ⟨rfl,by rw [Monadic.Facts.assoc_def α]; rfl⟩
  | (x,v)::l => by
    rw [Monadic.Facts.assoc_def α]
    simp only [listCase, pairCase]
    by_cases h : k = x
    · rw [pick h, lookup, ite_eq_left h.symm]
      exact .inl ⟨v,rfl,rfl⟩
    · rw [skip h, lookup, ite_eq_right (Ne.symm h)]
      exact assocRun k s l

theorem trySuccess [Nonempty α] [Nonempty β] {f : α → M H_hol_refs β H_hol_exn} {x msg a t}
    (run : f x s = (.success a,t)) : h_try f x msg s = (.success a,t) := by
  rw [Monadic.Facts.try_def α β, otherwiseM, run]

theorem tryFailure [Nonempty α] [Nonempty β] {f : α → M H_hol_refs β H_hol_exn} {x msg e t}
    (run : f x s = (.failure e,t)) : h_try f x msg s = (.failure (.Failure msg),t) := by
  rw [Monadic.Facts.try_def α β, otherwiseM, run]; rfl

theorem canSuccess {f : α → M H_hol_refs β H_hol_exn} {x a t}
    (run : f x s = (.success a,t)) : canM f x s = (.success True,t) := by
  simp only [canM, otherwiseM, ignoreBind, stExBind, run]; rfl

theorem canFailure {f : α → M H_hol_refs β H_hol_exn} {x e t}
    (run : f x s = (.failure e,t)) : canM f x s = (.success False,t) := by
  simp only [canM, otherwiseM, ignoreBind, stExBind, run]; rfl

theorem arityRun (n : MLString) (s) :
    (∃ k, lookup (h_the_type_constants s) n = some k ∧ h_get_type_arity n s = (.success k,s)) ∨
    (lookup (h_the_type_constants s) n = none ∧ ∃ e, h_get_type_arity n s = (.failure e,s)) := by
  rw [Monadic.Facts.get_type_arity_def,
    bindSuccess (op := h_get_the_type_constants) (a := h_the_type_constants s) rfl]
  exact (assocRun n s _).imp id fun h => ⟨h.1,_,h.2⟩

theorem constRun (n : MLString) (s) :
    (∃ k, lookup (h_the_term_constants s) n = some k ∧ h_get_const_type n s = (.success k,s)) ∨
    (lookup (h_the_term_constants s) n = none ∧ ∃ e, h_get_const_type n s = (.failure e,s)) := by
  rw [Monadic.Facts.get_const_type_def,
    bindSuccess (op := h_get_the_term_constants) (a := h_the_term_constants s) rfl]
  exact (assocRun n s _).imp id fun h => ⟨h.1,_,h.2⟩

theorem mkTypeRun (n : MLString) (l : List H_type) (s) :
    (lookup (h_the_type_constants s) n = some l.length ∧
      h_mk_type (n,l) s = (.success (.Tyapp n l),s)) ∨
    (lookup (h_the_type_constants s) n ≠ some l.length ∧ ∃ e, h_mk_type (n,l) s = (.failure e,s)) := by
  rw [Monadic.Facts.mk_type_def]
  rcases arityRun n s with ⟨k,e,run⟩ | ⟨e,x,run⟩
  · rw [bindSuccess (op := h_try _ _ _) (trySuccess run), e]
    by_cases h : k = l.length
    · rw [pick h]; exact .inl ⟨congrArg some h,rfl⟩
    · rw [skip h]; exact .inr ⟨fun e => h (Option.some.inj e),_,rfl⟩
  · rw [bindFailure (m := h_try _ _ _) (tryFailure run), e]
    exact .inr ⟨nofun,_,rfl⟩

theorem mkConstRun (n : MLString) (i : TySubst) (s) :
    (∃ a, lookup (h_the_term_constants s) n = some a ∧
      h_mk_const (n,i) s = (.success (.Const n (h_TYPE_SUBST i a)),s)) ∨
    (lookup (h_the_term_constants s) n = none ∧ ∃ e, h_mk_const (n,i) s = (.failure e,s)) := by
  rw [Monadic.Facts.mk_const_def]
  rcases constRun n s with ⟨k,e,run⟩ | ⟨e,x,run⟩
  · rw [bindSuccess (op := h_try _ _ _) (trySuccess run), typeSubstEq]
    exact .inl ⟨k,e,rfl⟩
  · rw [bindFailure (m := h_try _ _ _) (tryFailure run)]
    exact .inr ⟨e,_,rfl⟩

theorem mkCombRun {c f x} (hf : h_TERM c f) (hx : h_TERM c x) (hs : h_STATE c s) :
    (∃ b, h_typeof f = h_mk_fun_ty (h_typeof x) b ∧ h_mk_comb (f,x) s = (.success (.Comb f x),s)) ∨
    ((∀ b, h_typeof f ≠ h_mk_fun_ty (h_typeof x) b) ∧ ∃ e, h_mk_comb (f,x) s = (.failure e,s)) := by
  rw [Monadic.Facts.mk_comb_def, bindSuccess (op := h_type_of f) (typeRun hf hs),
    bindSuccess (op := h_type_of x) (typeRun hx hs)]
  let no : M H_hol_refs H_term H_hol_exn := h_raise_Failure (lit "mk_comb: types do not agree")
  rcases funCases no (fun a _ => cond (h_type_eq (h_typeof x) a) (stExReturn (.Comb f x)) no)
    (h_typeof f) with ⟨a,b,e,k⟩ | ⟨ne,k⟩
  · have k := congrFun k s
    by_cases h : h_type_eq (h_typeof x) a
    · rw [pick h] at k
      exact .inl ⟨b,(typeEq _ _).mp h ▸ e,k⟩
    · rw [skip h] at k
      refine .inr ⟨fun d z => h ((typeEq _ _).mpr ?_),_,k⟩
      exact (List.cons.inj (H_type.Tyapp.inj (e.symm.trans z)).2).1.symm
  · exact .inr ⟨fun _ => ne _ _,_,congrFun k s⟩

end Runs

section Results
variable {c : Ctx} {s : H_hol_refs}

theorem freeType (n a) : ∀ t, h_TERM c t → h_VFREE_IN (.Var n a) t → h_TYPE c a
  | .Var _ _, h, f => by
    have e := (H_term.Var.inj (show H_term.Var _ _ = .Var n a from f)).2
    exact e ▸ h
  | .Comb f x, h, k => k.elim (freeType n a f h.1) (freeType n a x h.2.1)
  | .Abs _ b, h, k => let ⟨_,_,_,_,ok⟩ := absParts h; freeType n a b ok k.2

theorem freesType {t x} (ht : h_TERM c t) (h : x ∈ h_frees t) :
    ∃ n a, x = H_term.Var n a ∧ h_TYPE c a :=
  let ⟨n,a,e,f⟩ := (memFrees t x).mp h
  ⟨n,a,e,freeType n a t ht f⟩

theorem freeslType : ∀ l, every (h_TERM c) l → ∀ x ∈ h_freesl l, ∃ n a, x = H_term.Var n a ∧ h_TYPE c a
  | [], _, x, h => by rw [h_freesl] at h; exact nomatch h
  | t::l, ok, x, h => by
    have ih := freeslType l fun y m => ok y (.tail _ m)
    rw [h_freesl] at ih h
    change x ∈ h_term_list_union (h_frees t) _ at h
    rw [Monadic.Facts.term_list_union_thm, memUnion] at h
    exact h.elim (freesType (ok t List.mem_cons_self)) (ih x)

theorem variantShape (l) (n a) : ∃ m, h_variant l (.Var n a) = .Var m a := by
  suffices h : ∀ v, ∀ n, v = H_term.Var n a → ∃ m, h_variant l v = .Var m a from h _ n rfl
  intro v
  induction l, v using h_variant.induct with
  | case1 l m b h ih =>
    intro n e
    obtain ⟨k,e⟩ := ih (strcat m (.implode [39])) (congrArg (H_term.Var _) (H_term.Var.inj e).2)
    exact ⟨k,by rw [h_variant, pick h]; exact e⟩
  | case2 | case3 | case4 => exact nofun
  | case5 l v h =>
    rintro n rfl
    exact ⟨n,by rw [h_variant, skip h]⟩

theorem variantTerm {l v} (h : h_TERM c v) : h_TERM c (h_variant l v) := by
  cases v with
  | Var n a =>
    obtain ⟨m,e⟩ := variantShape l n a
    rw [e]; exact h
  | _ =>
    rw [h_variant, shortcut fun _ => rfl]
    exact h

theorem destVarYields {t} (ht : h_TERM c t) : Yields s (h_dest_var t) fun p => t = .Var p.1 p.2 ∧ h_TYPE c p.2 := by
  cases t <;> rw [h_dest_var] <;> first | exact .ret ⟨rfl,ht⟩ | exact .fail _

theorem destConstYields {t} (std : Synth.h_is_std_sig (sigOf c)) (ht : h_TERM c t) :
    Yields s (h_dest_const t) fun p => h_TYPE c p.2 := by
  cases t <;> rw [h_dest_const] <;> first | exact .ret (typing std _ ht).2 | exact .fail _

theorem destCombYields {t} (ht : h_TERM c t) :
    Yields s (h_dest_comb t) fun p => t = .Comb p.1 p.2 ∧ h_TERM c p.1 ∧ h_TERM c p.2 := by
  cases t <;> rw [h_dest_comb] <;> first | exact .ret ⟨rfl,ht.1,ht.2.1⟩ | exact .fail _

theorem destAbsYields {t} (ht : h_TERM c t) :
    Yields s (h_dest_abs t) fun p => h_TERM c p.1 ∧ h_TERM c p.2 := by
  cases t <;> rw [h_dest_abs] <;> try exact .fail _
  obtain ⟨n,a,rfl,ty,ok⟩ := absParts ht
  exact .ret ⟨ty,ok⟩

theorem destEqYields {t} (std : Synth.h_is_std_sig (sigOf c)) (ht : h_TERM c t) :
    Yields s (h_dest_eq t) fun p => h_TERM c p.1 ∧ h_TERM c p.2 ∧ t = h_equation p.1 p.2 := by
  have fail : Yields s (h_raise_Failure (lit "dest_eq"))
    fun p : H_term × H_term => h_TERM c p.1 ∧ h_TERM c p.2 ∧ t = h_equation p.1 p.2 := .fail _
  cases t <;> try exact fail
  case Comb f y =>
    cases f <;> try exact fail
    case Comb h x =>
      cases h <;> try exact fail
      case Const n a =>
        rw [Monadic.Facts.dest_eq_def]
        simp only [h_term_CASE, nameCase, letIn, matchName]
        refine Yields.choose (fun name => .ret ⟨ht.1.2.1,ht.2.1,?_⟩) fun _ => fail
        change n = lit "=" at name
        subst n
        rw [eqHead (c := c) (a := a) (x := x) std ht.1]
        rfl

theorem constTerm {n a} (i : TySubst) (ok : Synth.h_theory_ok (theoryOf c)) (hi : Types c i)
    (e : lookup (tms c) n = some a) : h_TYPE c a ∧ h_TERM c (.Const n (h_TYPE_SUBST i a)) :=
  let b := (lookupFirst n a _).mp e
  let ty := ok.1 a ⟨n,b⟩
  ⟨ty,(Synth.Syntax.term_ok_def.2.1 (sigOf c) n _).mpr
    ⟨a,(flookup_eq _ _ _).mpr b,substType hi a ty,i,rfl⟩⟩

theorem equalsTerm (std : Synth.h_is_std_sig (sigOf c)) {a} (h : h_TYPE c a) : h_TERM c (equals a) :=
  (eqTerm std (x := .Var (lit "x") a) (y := .Var (lit "x") a) h h rfl).1.1

/-- Making an equation succeeds exactly when the two types agree. -/
theorem mkEqRun {x y} (hx : h_TERM c x) (hy : h_TERM c y) (hs : h_STATE c s) :
    (h_typeof x = h_typeof y ∧ h_mk_eq (x,y) s = (.success (h_equation x y),s)) ∨
    (h_typeof x ≠ h_typeof y ∧ ∃ e, h_mk_eq (x,y) s = (.failure e,s)) := by
  have std := standardSig hs.2.1
  have ty := (typing std x hx).2
  have tyA := varOk c (lit "A")
  have find : lookup (h_the_term_constants s) (lit "=") = some (eqTy (.Tyvar (lit "A"))) := by
    rw [hs.2.2.2.1]
    exact (lookupFirst _ _ _).mpr ((flookup_eq _ _ _).mp std.2.2)
  have head : h_mk_const (lit "=",[]) s = (.success (equals (.Tyvar (lit "A"))),s) := by
    rcases mkConstRun (lit "=") [] s with ⟨a,e,run⟩ | ⟨e,_⟩
    · rw [find] at e
      cases e
      rw [run, nilType]; rfl
    · rw [find] at e; exact nomatch e
  have inst : h_inst [(h_typeof x,h_aty)] (equals (.Tyvar (lit "A"))) s =
      (.success (equals (h_typeof x)),s) := by
    rw [instRun (fun p m => by
      cases List.mem_singleton.mp m; exact ⟨ty,tyA⟩) (equalsTerm std tyA) hs]
    rw [Synth.h_INST, equals, Synth.Syntax.INST_CORE_def.2.1]
    exact congrArg (fun t => (Exc.success (H_term.Const (lit "=") t),s)) (eqInstance (h_typeof x)).symm
  have hq := equalsTerm std ty
  have hqx := combTerm (b := h_mk_fun_ty (h_typeof x) h_bool_ty) std hq hx rfl
  have first : h_mk_comb (equals (h_typeof x),x) s = (.success (.Comb (equals (h_typeof x)) x),s) := by
    rcases mkCombRun hq hx hs with ⟨_,_,run⟩ | ⟨no,_⟩
    · exact run
    · exact absurd rfl (no _)
  rw [Monadic.Facts.mk_eq_def]
  have run : ∀ r, h_mk_comb (.Comb (equals (h_typeof x)) x,y) s = r →
      (uncurry fun _b2 _b3 => stExBind (h_type_of _b2) fun _b4 =>
        stExBind (h_mk_const (lit "=",[])) fun _b5 => stExBind (h_inst [(_b4,h_aty)] _b5) fun _b6 =>
          stExBind (h_mk_comb (_b6,_b2)) fun _b7 => stExBind (h_mk_comb (_b7,_b3)) fun _b8 =>
            stExReturn _b8 : H_term × H_term → M H_hol_refs H_term H_hol_exn) (x,y) s =
        pairCase r fun r t => (r,t) := by
    intro r e
    simp only [uncurry]
    rw [bindSuccess (op := h_type_of x) (typeRun hx hs), bindSuccess (op := h_mk_const _) head,
      bindSuccess (op := h_inst _ _) inst, bindSuccess (op := h_mk_comb _) first]
    obtain ⟨r,t⟩ := r
    cases r with
    | success a => exact (by rw [stExBind, e]; rfl)
    | failure a => exact (by rw [stExBind, e]; rfl)
  rcases mkCombRun hqx hy hs with ⟨b,e,k⟩ | ⟨no,_,k⟩
  · exact .inl ⟨(List.cons.inj (H_type.Tyapp.inj
      (show h_mk_fun_ty (h_typeof x) h_bool_ty = h_mk_fun_ty (h_typeof y) b from e)).2).1,
      trySuccess (run _ k)⟩
  · exact .inr ⟨fun e => no h_bool_ty (congrArg (h_mk_fun_ty · h_bool_ty) e),_,tryFailure (run _ k)⟩

theorem axiomsValid (hs : h_STATE c s) : every (h_THM c) (h_the_axioms s) := by
  rw [hs.2.2.2.2]
  intro _ m
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  refine Synth.Syntax.proves_rules.2.2.2.2.2.2.2.2.2 t (theoryOf c) ⟨contextTheoryOk hs.2.1,?_⟩
  obtain ⟨_,hl,ht⟩ := List.mem_flatten.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,List.mem_append_left _ ht⟩

end Results
end Hol2Lean.Candle.Monadic.Proof
