import Hol2Lean.Candle.Monadic.Instantiation

/- HOL4 exports a guarded induction principle with each recursive function.
   In particular the paired functions share an induction on types and lists
   of types. Use the same measures as for the generated definitions. -/
namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN add_eq listSize_mem)

theorem ind1 (f : α → Nat) (P : α → Prop)
    (step : ∀ a, (∀ x, f x < f a → P x) → P a) : ∀ a, P a :=
  fun a => (measure f).wf.induction a step

theorem indPair {α β γ δ : Type _} (P : α → β → Prop) (Q : γ → δ → Prop)
    (f : α → β → Nat) (g : γ → δ → Nat)
    (left : ∀ a b, (∀ x y, g x y < f a b → Q x y) → P a b)
    (right : ∀ c d, (∀ a b, f a b < g c d → P a b) → (∀ x y, g x y < g c d → Q x y) → Q c d) :
    (∀ a b, P a b) ∧ (∀ c d, Q c d) :=
  let m : (α × β) ⊕ (γ × δ) → Nat := Sum.elim (uncurry f) (uncurry g)
  let C : (α × β) ⊕ (γ × δ) → Prop := Sum.elim (uncurry P) (uncurry Q)
  let go (z) : C z := (measure m).wf.induction (C := C) z fun
    | .inl (a,b), ih => left a b fun x y => ih (.inr (x,y))
    | .inr (c,d), ih => right c d (fun x y => ih (.inl (x,y))) (fun x y => ih (.inr (x,y)))
  ⟨fun a b => go (.inl (a,b)), fun c d => go (.inr (c,d))⟩

private def smaller := "
  repeat' apply And.intro
  all_goals simp only [All, Imp, Prod.mk.injEq, and_imp, holds, listSet]
  all_goals intros
  all_goals first | apply ih | apply jh
  all_goals subst_vars
  all_goals simp only [h_type_size, h_my_term_size, retrySize, listSize, List.length_cons, add_eq, id, bit1]
  all_goals try have := Synth.listSize_mem (f := h_type_size) ‹_ ∈ _›
  all_goals try have := Synth.listSize_mem (f := h_type_size) ‹_ ∈ _›
  all_goals omega"

private def paired (a b : String) := s!"intro P Q h
  refine indPair P Q (fun x y => {a}) (fun x y => {b}) (fun x y ih => h.1 x y ?_) (fun x y ih jh => h.2 x y ?_)" ++ smaller

def inductionGroup (names : List String) (m : String) (arity : Nat) :=
  let (lemma, vs) := match arity with
    | 1 => ("ind1", "x")
    | 2 => ("Synth.ind2", "x y")
    | _ => ("Synth.ind3", "x y z")
  names.map fun n => (n ++ "_ind", s!"intro P h
  apply {lemma} (fun {if arity == 1 then vs else "(" ++ vs.replace " " "," ++ ")"} => {m}) P
  intro {vs} ih
  apply h" ++ smaller)

def inductionProofs : List (String × String) :=
  inductionGroup ["type_of","type_vars_in_term","frees"] "h_my_term_size x" 1 ++
  inductionGroup ["tyvars"] "h_type_size x" 1 ++
  inductionGroup ["term_eq","term_cmp"] "h_my_term_size x" 2 ++
  inductionGroup ["freesin","vfree_in","vsubst_aux"] "h_my_term_size y" 2 ++
  inductionGroup ["term_union"] "x.length + y.length" 2 ++
  inductionGroup ["first_dup"] "x.length" 2 ++
  inductionGroup ["term_remove","term_image","map","forall","assoc"] "y.length" 2 ++
  inductionGroup ["rev_assocd_term","rev_assocd_type"] "y.length" 3 ++
  inductionGroup ["orda","raconv"] "h_my_term_size y" 3 ++
  inductionGroup ["inst_aux"] "h_my_term_size z" 3 ++
  (["TRANS","PROVE_HYP","EQ_MP","DEDUCT_ANTISYM_RULE","MK_COMB"].map fun n =>
    (n ++ "_ind", "intro P h a b\n  cases a <;> cases b <;> apply h")) ++
  (["alphavars","ordav"].map fun n => (n ++ "_ind", "intro P h l
  induction l with
  | nil => exact h.1
  | cons p l ih => exact fun x y => h.2 _ _ _ _ _ fun _ => ih x y")) ++
  [("ALPHA_THM_ind","intro P h a b c\n  cases a <;> apply h"),
   ("type_eq_ind", paired "h_type_size x" "listSize h_type_size x"),
   ("type_cmp_ind", paired "h_type_size x" "listSize h_type_size x"),
   ("type_subst_ind", paired "h_type_size y" "listSize h_type_size y"),
   ("variant_ind", "intro P h
  apply Synth.ind2 (fun (l,v) => remaining l v) P
  intro l v ih
  exact h l v fun x a ⟨hit, e⟩ => ih _ _ (by subst v; exact fewer _ _ _ _ hit)")]

end Hol2Lean.Candle.Monadic
