import Hol2Lean.Candle.Monadic.Proof.Updates

/- Clash is internal to type instantiation. No other operation raises it, on
   any input and in any state. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_term_CASE h_type_CASE)

/-- No run of m ends in state t with a clash on u. -/
def Quiet {σ : Type _} (u : H_term) (t : σ) (m : M σ α H_hol_exn) :=
  ∀ s, ¬m s = (.failure (.Clash u),t)

section
variable {σ : Type _} {u : H_term} {t : σ}

theorem Quiet.ret (a : α) : Quiet u t (stExReturn a) := fun _ e => nomatch congrArg Prod.fst e

theorem Quiet.fail {t : H_hol_refs} (msg) : Quiet u t (h_raise_Failure (a0 := α) msg) :=
  fun _ e => nomatch congrArg Prod.fst e

theorem Quiet.bind {m : M σ α H_hol_exn} {f : α → M σ β H_hol_exn} (h : Quiet u t m)
    (k : ∀ a, Quiet u t (f a)) : Quiet u t (stExBind m f) := by
  intro s e
  match r : m s with
  | (.success a,s') => exact k a s' ((by rw [stExBind, r] : f a s' = stExBind m f s).trans e)
  | (.failure x,s') =>
    have e := (bindFailure r f).symm.trans e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e |>.imp Exc.failure.inj id
    exact h s r

theorem Quiet.ignore {m : M σ α H_hol_exn} {k : M σ β H_hol_exn} (h : Quiet u t m)
    (r : Quiet u t k) : Quiet u t (ignoreBind m k) := .bind h fun _ => r

theorem Quiet.choose {p : Prop} {a b : M σ α H_hol_exn} (h : Quiet u t a) (k : Quiet u t b) :
    Quiet u t (cond p a b) := by
  by_cases e : p
  · rw [pick e]; exact h
  · rw [skip e]; exact k

theorem Quiet.list {l : List β} {n : M σ α H_hol_exn} {f} (h : Quiet u t n)
    (k : ∀ x l, Quiet u t (f x l)) : Quiet u t (listCase l n f) := by
  cases l <;> first | exact h | exact k _ _

theorem Quiet.option {o : Option β} {n : M σ α H_hol_exn} {f} (h : Quiet u t n)
    (k : ∀ x, Quiet u t (f x)) : Quiet u t (optionCase o n f) := by
  cases o <;> first | exact h | exact k _

theorem Quiet.term {x} {a b c d : _ → _ → M σ α H_hol_exn} (ha : ∀ n y, Quiet u t (a n y))
    (hb : ∀ n y, Quiet u t (b n y)) (hc : ∀ n y, Quiet u t (c n y)) (hd : ∀ n y, Quiet u t (d n y)) :
    Quiet u t (h_term_CASE x a b c d) := by
  cases x <;> first | exact ha _ _ | exact hb _ _ | exact hc _ _ | exact hd _ _

theorem Quiet.type {x} {a : _ → M σ α H_hol_exn} {b} (ha : ∀ n, Quiet u t (a n))
    (hb : ∀ n y, Quiet u t (b n y)) : Quiet u t (h_type_CASE x a b) := by
  cases x <;> first | exact ha _ | exact hb _ _

theorem Quiet.thm {x} {a : _ → _ → M σ α H_hol_exn} (h : ∀ l c, Quiet u t (a l c)) :
    Quiet u t (h_thm_CASE x a) := by cases x; exact h _ _

theorem Quiet.name {n} {f : _ → M σ α H_hol_exn} (h : ∀ l, Quiet u t (f l)) :
    Quiet u t (nameCase n f) := h _
theorem Quiet.local {x : β} {f : _ → M σ α H_hol_exn} (h : ∀ x, Quiet u t (f x)) :
    Quiet u t (letIn f x) := h _
theorem Quiet.pair {p : β × γ} {f : _ → _ → M σ α H_hol_exn} (h : ∀ x y, Quiet u t (f x y)) :
    Quiet u t (pairCase p f) := h _ _
theorem Quiet.split {p : β × γ} {f : _ → _ → M σ α H_hol_exn} (h : ∀ x y, Quiet u t (f x y)) :
    Quiet u t (uncurry f p) := h _ _

theorem Quiet.total {m : M σ α H_hol_exn} (h : ∀ s, ∃ a s', m s = (.success a,s')) : Quiet u t m :=
  fun s e => let ⟨_,_,k⟩ := h s; nomatch congrArg Prod.fst (k.symm.trans e)

/-- Catching a failure replaces it with one that carries a message. -/
theorem Quiet.tried [Nonempty α] [Nonempty β] {t : H_hol_refs} {f : α → M H_hol_refs β H_hol_exn}
    {x msg} : Quiet u t (h_try f x msg) := by
  intro s e
  match r : f x s with
  | (.success a,s') => exact nomatch congrArg Prod.fst ((trySuccess r).symm.trans e)
  | (.failure x,s') => exact nomatch congrArg Prod.fst ((tryFailure r).symm.trans e)

theorem Quiet.can {α β : Type _} {t : H_hol_refs} {f : α → M H_hol_refs β H_hol_exn} {x} : Quiet u t (canM f x) := by
  refine .total fun s => ?_
  match r : f x s with
  | (.success a,s') => exact ⟨_,_,canSuccess r⟩
  | (.failure x,s') => exact ⟨_,_,canFailure r⟩

end

section
variable {u : H_term} {t : H_hol_refs}
theorem quietTypes : Quiet u t h_get_the_type_constants := .total fun _ => ⟨_,_,rfl⟩
theorem quietConsts : Quiet u t h_get_the_term_constants := .total fun _ => ⟨_,_,rfl⟩
theorem quietAxioms : Quiet u t h_get_the_axioms := .total fun _ => ⟨_,_,rfl⟩
theorem quietContext : Quiet u t h_get_the_context := .total fun _ => ⟨_,_,rfl⟩
theorem quietSetTypes (x) : Quiet u t (h_set_the_type_constants x) := .total fun _ => ⟨_,_,rfl⟩
theorem quietSetConsts (x) : Quiet u t (h_set_the_term_constants x) := .total fun _ => ⟨_,_,rfl⟩
theorem quietSetAxioms (x) : Quiet u t (h_set_the_axioms x) := .total fun _ => ⟨_,_,rfl⟩
theorem quietSetContext (x) : Quiet u t (h_set_the_context x) := .total fun _ => ⟨_,_,rfl⟩
end

/- Follow the shape of a program. Every step matches the head symbol, and
   the remaining goals are calls to other operations. -/
local macro "quiet" : tactic => `(tactic| repeat' with_reducible first
  | assumption
  | exact Quiet.ret _ | exact Quiet.fail _ | exact Quiet.tried | exact Quiet.can
  | exact quietTypes | exact quietConsts | exact quietAxioms | exact quietContext
  | exact quietSetTypes _ | exact quietSetConsts _ | exact quietSetAxioms _ | exact quietSetContext _
  | refine Quiet.bind ?_ fun _ => ?_ | refine Quiet.ignore ?_ ?_ | refine Quiet.choose ?_ ?_
  | refine Quiet.list ?_ fun _ _ => ?_ | refine Quiet.option ?_ fun _ => ?_
  | refine Quiet.term (fun _ _ => ?_) (fun _ _ => ?_) (fun _ _ => ?_) fun _ _ => ?_
  | refine Quiet.type (fun _ => ?_) fun _ _ => ?_ | refine Quiet.thm fun _ _ => ?_
  | refine Quiet.name fun _ => ?_ | refine Quiet.local fun _ => ?_
  | refine Quiet.pair fun _ _ => ?_ | refine Quiet.split fun _ _ => ?_)

theorem quietMap {σ : Type _} {u} {t : σ} {f : α → M σ β H_hol_exn} (h : ∀ x, Quiet u t (f x)) :
    ∀ l, Quiet u t (h_map f l)
  | [] => by rw [h_map]; exact .ret _
  | x::l => by
    rw [h_map]; exact .bind (h x) fun _ => .bind (quietMap h l) fun _ => .ret _

theorem quietAll {σ : Type _} {u} {t : σ} {f : α → M σ Prop H_hol_exn} (h : ∀ x, Quiet u t (f x)) :
    ∀ l, Quiet u t (h_forall f l)
  | [] => by rw [h_forall]; exact .ret _
  | x::l => by
    rw [h_forall]; exact .bind (h x) fun _ => .choose (quietAll h l) (.ret _)

theorem quietImage {σ : Type _} {u} {t : σ} {f : H_term → M σ H_term H_hol_exn}
    (h : ∀ x, Quiet u t (f x)) : ∀ l, Quiet u t (h_term_image f l)
  | [] => by rw [h_term_image]; exact .ret _
  | x::l => by
    rw [h_term_image]; exact .bind (h x) fun _ => .bind (quietImage h l) fun _ => .ret _

section Calls
variable {u : H_term} {t : H_hol_refs}

theorem quietAssoc [Nonempty α] (k) (l : List (MLString × α)) : Quiet u t (h_assoc k l) := by
  intro s e
  rcases assocRun k s l with ⟨_,_,r⟩ | ⟨_,r⟩ <;> exact nomatch congrArg Prod.fst (r.symm.trans e)

/-- The result type of an application is found with dest_type. -/
theorem quietDestType (x) : Quiet u t (h_dest_type x) := by rw [h_dest_type]; quiet

theorem quietTypeOf : ∀ x, Quiet u t (h_type_of x)
  | .Var .. | .Const .. => by rw [h_type_of]; quiet
  | .Comb f _ => by have := quietTypeOf f; rw [h_type_of]; quiet; exact quietDestType _
  | .Abs _ b => by have := quietTypeOf b; rw [h_type_of]; quiet

theorem quietDestVar (x) : Quiet u t (h_dest_var x) := by rw [h_dest_var]; quiet
theorem quietDestComb (x) : Quiet u t (h_dest_comb x) := by rw [h_dest_comb]; quiet
theorem quietDestAbs (x) : Quiet u t (h_dest_abs x) := by rw [h_dest_abs]; quiet
theorem quietDestEq (x) : Quiet u t (h_dest_eq x) := by rw [h_dest_eq]; quiet
theorem quietMkAbs (x y) : Quiet u t (h_mk_abs (x,y)) := by rw [h_mk_abs]; quiet
theorem quietMkType (n l) : Quiet u t (h_mk_type (n,l)) := by rw [h_mk_type]; quiet
theorem quietMkConst (n l) : Quiet u t (h_mk_const (n,l)) := by rw [h_mk_const]; quiet
theorem quietMkEq (x y) : Quiet u t (h_mk_eq (x,y)) := by rw [h_mk_eq]; exact .tried
theorem quietMkComb (x y) : Quiet u t (h_mk_comb (x,y)) := by
  have hx := quietTypeOf (u := u) (t := t) x
  have hy := quietTypeOf (u := u) (t := t) y
  rw [h_mk_comb]; quiet
theorem quietSafeEq (x y) : Quiet u t (h_safe_mk_eq x y) := by
  have hx := quietTypeOf (u := u) (t := t) x
  rw [h_safe_mk_eq]; quiet
theorem quietConstType (n) : Quiet u t (h_get_const_type n) := by
  have h := quietAssoc (α := H_type) (u := u) (t := t) n
  rw [h_get_const_type]; exact .bind quietConsts h

theorem quietAddType (n k) : Quiet u t (h_add_type (n,k)) := by rw [h_add_type]; quiet
theorem quietAddConstants (l) : Quiet u t (h_add_constants l) := by rw [h_add_constants]; quiet
theorem quietAddDef (d) : Quiet u t (h_add_def d : M _ _ H_hol_exn) := by rw [h_add_def]; quiet

theorem quietSubst (i x) : Quiet u t (h_vsubst i x) := by
  rw [h_vsubst]
  refine .choose (.ret _) (.bind (quietAll (fun p => ?_) i) fun _ => .choose (.ret _) (.fail _))
  exact .split fun x y => .bind (quietTypeOf x) fun _ => .bind (quietDestVar y) fun _ => .ret _

theorem quietREFL (x) : Quiet u t (h_REFL x) := by
  have h := quietSafeEq (u := u) (t := t); rw [h_REFL]; exact .bind (h _ _) fun _ => .ret _
theorem quietTRANS : ∀ p q, Quiet u t (h_TRANS p q)
  | .Sequent .., .Sequent .. => by rw [h_TRANS]; quiet
theorem quietSYM : ∀ p, Quiet u t (h_SYM p)
  | .Sequent .. => by rw [h_SYM]; quiet
theorem quietEQMP : ∀ p q, Quiet u t (h_EQ_MP p q)
  | .Sequent .., .Sequent .. => by rw [h_EQ_MP]; quiet
theorem quietASSUME (x) : Quiet u t (h_ASSUME x) := by
  have h := quietTypeOf (u := u) (t := t) x; rw [h_ASSUME]; quiet
theorem quietBETA (x) : Quiet u t (h_BETA x) := by
  have h := quietSafeEq (u := u) (t := t); rw [h_BETA]; quiet; exact h _ _
theorem quietPROVE {σ : Type _} {t : σ} : ∀ p q, Quiet u t (h_PROVE_HYP p q)
  | .Sequent .., .Sequent .. => by rw [h_PROVE_HYP]; quiet
theorem quietDEDUCT : ∀ p q, Quiet u t (h_DEDUCT_ANTISYM_RULE p q)
  | .Sequent .., .Sequent .. => by
    have h := quietSafeEq (u := u) (t := t); rw [h_DEDUCT_ANTISYM_RULE]; quiet; exact h _ _
theorem quietABS (v) : ∀ p, Quiet u t (h_ABS v p)
  | .Sequent .. => by
    have h := quietSafeEq (u := u) (t := t); rw [h_ABS]; quiet; exact h _ _
theorem quietMKCOMB : ∀ p q, Quiet u t (h_MK_COMB (p,q))
  | .Sequent .., .Sequent .. => by
    have h := quietSafeEq (u := u) (t := t)
    have k := quietTypeOf (u := u) (t := t)
    rw [h_MK_COMB]; quiet <;> first | exact h _ _ | exact k _
theorem quietALPHA (l c) : ∀ p, Quiet u t (h_ALPHA_THM p (l,c))
  | .Sequent .. => by
    have h := quietMap (quietTypeOf (u := u) (t := t)); rw [h_ALPHA_THM]; quiet; exact h _
theorem quietINST (i) : ∀ p, Quiet u t (h_INST i p)
  | .Sequent .. => by
    rw [h_INST]
    exact .bind (quietImage (quietSubst i) _) fun _ => .bind (quietSubst i _) fun _ => .ret _

theorem quietNewType (n k) : Quiet u t (h_new_type (n,k)) := by
  rw [h_new_type]; exact .ignore (quietAddType n k) (quietAddDef _)
theorem quietNewConstant (n a) : Quiet u t (h_new_constant (n,a)) := by
  rw [h_new_constant]; exact .ignore (quietAddConstants _) (quietAddDef _)
theorem quietNewAxiom (x) : Quiet u t (h_new_axiom x) := by
  have h := quietTypeOf (u := u) (t := t) x
  have k := quietAddDef (u := u) (t := t)
  rw [h_new_axiom]; quiet; exact k _
theorem quietSpecification : ∀ p, Quiet u t (h_new_specification p)
  | .Sequent .. => by
    have h := quietAddDef (u := u) (t := t)
    have k := quietAddConstants (u := u) (t := t)
    have d := quietDestEq (u := u) (t := t)
    have v := quietDestVar (u := u) (t := t)
    rw [h_new_specification]
    refine .bind (quietMap (fun _ => ?_) _) fun _ => ?_
    all_goals quiet
    all_goals first | exact h _ | exact k _ | exact d _ | exact v _
theorem quietBasicDefinition (x) : Quiet u t (h_new_basic_definition x) := by
  rw [h_new_basic_definition]; exact .bind (quietASSUME x) quietSpecification
theorem quietTypeDefinition (n a r p) : Quiet u t (h_new_basic_type_definition (n,a,r,p)) := by
  rw [Monadic.Facts.new_basic_type_definition_def]
  quiet
  all_goals first
    | exact quietTypeOf _ | exact quietAddType _ _ | exact quietAddConstants _ | exact quietAddDef _
    | exact quietMkType _ _ | exact quietMkConst _ _ | exact quietMkComb _ _ | exact quietSafeEq _ _

end Calls
end Hol2Lean.Candle.Monadic.Proof
