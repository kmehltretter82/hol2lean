import Hol2Lean.Candle.Semantics.Sets
import Hol2Lean.Candle.Monadic.Proof.Names

/- The meaning of types, terms and sequents, after holSemanticsScript.sml.
   These definitions interpret the syntax generated from holSyntax. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Standard Monadic.Proof
open Monadic (Sig h_mk_fun_ty h_bool_ty)
open Synth (H_type H_term h_typeof h_TYPE_SUBST h_tyvars h_term_ok h_has_type h_theory_ok h_hypset_ok
  h_is_std_sig h_type_ok)

variable {U : Type u}

abbrev TyAss (U : Type u) := MLString → List U → U
abbrev TmAss (U : Type u) := MLString → List U → U
abbrev Interp (U : Type u) := TyAss U × TmAss U
abbrev TyVal (U : Type u) := MLString → U
abbrev TmVal (U : Type u) := MLString × H_type → U
abbrev Valuation (U : Type u) := TyVal U × TmVal U

/-- The type variables of a type, sorted as HOL4 passes them to constants. -/
noncomputable def sortedVars (a : H_type) : List MLString :=
  (stringSort ((h_tyvars a).map MLString.bytes)).map MLString.implode

theorem memSorted (a v) : v ∈ sortedVars a ↔ v ∈ h_tyvars a := by
  constructor
  · intro m
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp ((stringSortMember _ _).mp k)
    exact h
  · intro m
    exact List.mem_map.mpr ⟨v.bytes,(stringSortMember _ _).mpr (List.mem_map.mpr ⟨v,m,rfl⟩),rfl⟩

noncomputable def typesem (δ : TyAss U) (τ : TyVal U) : H_type → U
  | .Tyvar s => τ s
  | .Tyapp n l => δ n (l.attach.map fun a => typesem δ τ a.1)
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem a.2; simp_wf; omega

theorem typesemApp (δ : TyAss U) (τ n l) : typesem δ τ (.Tyapp n l) = δ n (l.map (typesem δ τ)) := by
  rw [typesem]; exact congrArg (δ n) List.attach_map_val

/- A constant at an instance of its declared type is applied to the meanings
   of the types chosen for the variables. -/

private theorem substVars {i j : List (H_type × H_type)} : ∀ a, h_TYPE_SUBST i a = h_TYPE_SUBST j a →
    ∀ v ∈ h_tyvars a, h_TYPE_SUBST i (.Tyvar v) = h_TYPE_SUBST j (.Tyvar v) :=
  Synth.type_induct (fun n e v m => by
    rw [Synth.Syntax.tyvars_def.1] at m
    exact List.mem_singleton.mp m ▸ e) fun n l ih e v m => by
    rw [Synth.Syntax.TYPE_SUBST_def.2, Synth.Syntax.TYPE_SUBST_def.2] at e
    replace e := (H_type.Tyapp.inj e).2
    rw [Synth.Syntax.tyvars_def.2] at m
    clear n
    induction l with
    | nil => exact nomatch m
    | cons a l more =>
      have e := List.cons.inj e
      exact ((memUnion v _ _).mp m).elim (ih a List.mem_cons_self e.1 v)
        (fun k => more (fun b k => ih b (.tail _ k)) k e.2)

/- Types. -/

theorem typesemSubst (j) (δ : TyAss U) (τ) : ∀ a,
    typesem δ τ (h_TYPE_SUBST j a) = typesem δ (fun x => typesem δ τ (h_TYPE_SUBST j (.Tyvar x))) a :=
  Synth.type_induct (fun n => by rw [typesem]) fun n l ih => by
    rw [Synth.Syntax.TYPE_SUBST_def.2, typesemApp, typesemApp, List.map_map]
    exact congrArg (δ n) (List.map_congr_left ih)

theorem typesemVars {δ : TyAss U} {τ τ' : TyVal U} : ∀ a, (∀ x ∈ h_tyvars a, τ' x = τ x) →
    typesem δ τ' a = typesem δ τ a :=
  Synth.type_induct (fun n h => by
    rw [typesem, typesem]; exact h n (by rw [Synth.Syntax.tyvars_def.1]; exact List.mem_cons_self)) fun n l ih h => by
    rw [typesemApp, typesemApp]
    refine congrArg (δ n) ?_
    rw [Synth.Syntax.tyvars_def.2] at h
    clear n
    induction l with
    | nil => rfl
    | cons a l more =>
      rw [List.map_cons, List.map_cons, ih a List.mem_cons_self fun x m => h x ((memUnion x _ _).mpr (.inl m)),
        more (fun b k => ih b (.tail _ k)) fun x m => h x ((memUnion x _ _).mpr (.inr m))]

theorem typesemSig {sig : FMap MLString Nat} {δ δ' : TyAss U} {τ} : ∀ a, h_type_ok sig a →
    (∀ n k, sig.val n k → δ' n = δ n) → typesem δ' τ a = typesem δ τ a :=
  Synth.type_induct (fun n _ _ => by rw [typesem, typesem]) fun n l ih ok h => by
    have ok := Eq.mp (Synth.Syntax.type_ok_def.2 sig n l) ok
    rw [typesemApp, typesemApp, h n _ ((flookup_eq _ _ _).mp ok.1)]
    exact congrArg (δ n) (List.map_congr_left fun a m => ih a m (ok.2 a m) h)

section
variable (mem : U → U → Prop)

def inhabited (s : U) := ∃ x, mem x s

def IsTypeAssignment (sig : FMap MLString Nat) (δ : TyAss U) := ∀ n k, sig.val n k →
  ∀ l : List U, l.length = k ∧ every (inhabited mem) l → inhabited mem (δ n l)
def IsTypeValuation (τ : TyVal U) := ∀ x, inhabited mem (τ x)
end

theorem typesemInhabited {mem : U → U → Prop} {sig : FMap MLString Nat} {δ : TyAss U} {τ} (hτ : IsTypeValuation mem τ)
    (hδ : IsTypeAssignment mem sig δ) : ∀ a, h_type_ok sig a → inhabited mem (typesem δ τ a) :=
  Synth.type_induct (fun n _ => by rw [typesem]; exact hτ n) fun n l ih ok => by
    have ok := Eq.mp (Synth.Syntax.type_ok_def.2 sig n l) ok
    rw [typesemApp]
    refine hδ n _ ((flookup_eq _ _ _).mp ok.1) _ ⟨List.length_map _,fun x m => ?_⟩
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp m
    exact ih a here (ok.2 a here)

/-- The name n takes the value of f at every choice of the type variables vs.
    As in HOL4, the names and the values may have any type. -/
def Interprets {α : Type v} {β : Type w} (mem : U → U → Prop) (γ : α → List U → β) (n : α) (vs : List MLString)
    (f : List U → β) := ∀ τ, IsTypeValuation mem τ → γ n (vs.map τ) = f (vs.map τ)

/- Terms. Set-theoretic choice needs a nonempty universe. -/

variable [Nonempty U]

noncomputable def instanceOf (sig : FMap MLString H_type) (i : Interp U) (n : MLString) (a : H_type) :
    TyVal U → U :=
  Classical.epsilon fun f => ∀ b j, flookup sig n = some b → a = h_TYPE_SUBST j b →
    f = fun τ => i.2 n ((sortedVars b).map fun v => typesem i.1 τ (h_TYPE_SUBST j (.Tyvar v)))

theorem instanceEq {sig : FMap MLString H_type} {i : Interp U} {n b j} (h : flookup sig n = some b) (τ) :
    instanceOf sig i n (h_TYPE_SUBST j b) τ =
      i.2 n ((sortedVars b).map fun v => typesem i.1 τ (h_TYPE_SUBST j (.Tyvar v))) := by
  have some : ∃ f : TyVal U → U, ∀ c k, flookup sig n = some c → h_TYPE_SUBST j b = h_TYPE_SUBST k c →
      f = fun τ => i.2 n ((sortedVars c).map fun v => typesem i.1 τ (h_TYPE_SUBST k (.Tyvar v))) := by
    refine ⟨fun τ => i.2 n ((sortedVars b).map fun v => typesem i.1 τ (h_TYPE_SUBST j (.Tyvar v))),
      fun c k hc e => ?_⟩
    obtain rfl := Option.some.inj (h.symm.trans hc)
    exact funext fun τ => congrArg (i.2 n) (List.map_congr_left fun v m =>
    congrArg (typesem i.1 τ) (substVars b e v ((memSorted b v).mp m)))
  exact congrFun (Classical.epsilon_spec some b j h rfl) τ

section
variable (mem : U → U → Prop)

def IsTermAssignment (sig : FMap MLString H_type) (δ : TyAss U) (γ : TmAss U) := ∀ n a, sig.val n a →
  ∀ τ : TyVal U, IsTypeValuation mem τ → mem (γ n ((sortedVars a).map τ)) (typesem δ τ a)
def IsTermValuation (sig : FMap MLString Nat) (δ : TyAss U) (τ : TyVal U) (σ : TmVal U) :=
  ∀ n a, h_type_ok sig a → mem (σ (n,a)) (typesem δ τ a)
def IsValuation (sig : FMap MLString Nat) (δ : TyAss U) (v : Valuation U) :=
  IsTypeValuation mem v.1 ∧ IsTermValuation mem sig δ v.1 v.2

noncomputable def termsem (sig : FMap MLString H_type) (i : Interp U) (v : Valuation U) : H_term → U
  | .Var x a => v.2 (x,a)
  | .Const n a => instanceOf sig i n a v.1
  | .Comb f x => apply mem (termsem sig i v f) (termsem sig i v x)
  | .Abs (.Var x a) b => abstract mem (typesem i.1 v.1 a) (typesem i.1 v.1 (h_typeof b))
      fun m => termsem sig i (v.1,update (x,a) m v.2) b
  | .Abs .. => arb

/-- i satisfies a sequent if the conclusion holds in every valuation that
    makes the hypotheses true. -/
def Satisfies (i : Interp U) (s : Sig × List H_term × H_term) := ∀ v,
  IsValuation mem s.1.1 i.1 v ∧ every (fun t => termsem mem s.1.2 i v t = trueSet mem) s.2.1 →
    termsem mem s.1.2 i v s.2.2 = trueSet mem

def IsInterpretation (sig : Sig) (i : Interp U) :=
  IsTypeAssignment mem sig.1 i.1 ∧ IsTermAssignment mem sig.2 i.1 i.2

def IsStdTypes (δ : TyAss U) := (∀ a b, δ (lit "fun") [a,b] = funspace mem a b) ∧ δ (lit "bool") [] = two mem

noncomputable def equality (l : List U) : U :=
  abstract mem (hd l) (funspace mem (hd l) (two mem)) fun x =>
    abstract mem (hd l) (two mem) fun y => boolean mem (x = y)

def IsStdInterpretation (i : Interp U) :=
  IsStdTypes mem i.1 ∧ Interprets mem i.2 (lit "=") [lit "A"] (equality mem)

/-- A model of a theory is a standard interpretation in which all its
    axioms hold. -/
def Models (i : Interp U) (thy : Thy) := IsInterpretation mem thy.1 i ∧ IsStdInterpretation mem i ∧
  ∀ p, thy.2 p → Satisfies mem i (thy.1,[],p)

/-- Semantic consequence, with the well-formedness conditions of HOL4. -/
def Entails (j : Thy × List H_term) (c : H_term) := h_theory_ok j.1 ∧ every (h_term_ok j.1.1) (c::j.2) ∧
  every (fun p => h_has_type p (.Tyapp (lit "bool") [])) (c::j.2) ∧ h_hypset_ok j.2 ∧
  ∀ i, Models mem i j.1 → Satisfies mem i (j.1.1,j.2,c)

def IsStructure (sig : Sig) (i : Interp U) (v : Valuation U) := h_is_std_sig sig ∧
  IsStdInterpretation mem i ∧ IsInterpretation mem sig i ∧ IsValuation mem sig.1 i.1 v
end

variable {mem : U → U → Prop}

theorem typesemFun {δ : TyAss U} (h : IsStdTypes mem δ) (τ a b) :
    typesem δ τ (h_mk_fun_ty a b) = funspace mem (typesem δ τ a) (typesem δ τ b) :=
  (typesemApp δ τ _ _).trans (h.1 _ _)

theorem typesemBool {δ : TyAss U} (h : IsStdTypes mem δ) (τ) : typesem δ τ h_bool_ty = two mem :=
  (typesemApp δ τ _ _).trans h.2

end Hol2Lean.Candle.Semantics
