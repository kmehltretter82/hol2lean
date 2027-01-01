import Hol2Lean.Logic

/- What a HOL term means in Lean. The meaning depends on a Lean type for each
   type operator and a table with a Lean value for each constant. `Denotes`
   has one rule per term former, and a term has at most one meaning.
   Translation tools are not trusted: for each statement they build a `Code`,
   and Lean's kernel compares it with the source term and the emitted text. -/
namespace Hol2Lean.Meaning
open scoped SourceNames

/-- Lean types for the source type operators. HOL types are never empty. -/
structure Operators where
  named : String → Type
  binary : String → Type → Type → Type
  ternary : String → Type → Type → Type → Type
  named_inhabited : ∀ n, Nonempty (named n)
  binary_inhabited : ∀ n a b, Nonempty a → Nonempty b → Nonempty (binary n a b)
  ternary_inhabited : ∀ n a b c, Nonempty a → Nonempty b → Nonempty c → Nonempty (ternary n a b c)

variable {O : Operators}

def Den (O : Operators) (δ : String → Type) : Ty → Type
  | .param n => δ n
  | .bool => Prop
  | .nat => Nat
  | .named n => O.named n
  | .binary n a b => O.binary n (Den O δ a) (Den O δ b)
  | .ternary n a b c => O.ternary n (Den O δ a) (Den O δ b) (Den O δ c)
  | .fn a b => Den O δ a → Den O δ b
  | .list a => List (Den O δ a)

theorem Den.nonempty {δ : String → Type} (h : ∀ n, Nonempty (δ n)) : ∀ a, Nonempty (Den O δ a)
  | .param n => h n
  | .bool => ⟨True⟩
  | .nat => ⟨(0 : Nat)⟩
  | .named n => O.named_inhabited n
  | .binary n a b => O.binary_inhabited n _ _ (Den.nonempty h a) (Den.nonempty h b)
  | .ternary n a b c =>
    O.ternary_inhabited n _ _ _ (Den.nonempty h a) (Den.nonempty h b) (Den.nonempty h c)
  | .fn _ b => (Den.nonempty h b).elim fun y => ⟨fun _ => y⟩
  | .list _ => ⟨([] : List _)⟩

theorem Den.subst {δ : String → Type} (σ : Subst) :
    ∀ a, Den O (fun n => Den O δ (σ.ty (.param n))) a = Den O δ (σ.ty a)
  | .param _ | .bool | .nat | .named _ => rfl
  | .binary n a b => by
    show O.binary n (Den O _ a) (Den O _ b) = O.binary n (Den O δ (σ.ty a)) (Den O δ (σ.ty b))
    rw [Den.subst σ a, Den.subst σ b]
  | .ternary n a b c => by
    show O.ternary n (Den O _ a) (Den O _ b) (Den O _ c) =
      O.ternary n (Den O δ (σ.ty a)) (Den O δ (σ.ty b)) (Den O δ (σ.ty c))
    rw [Den.subst σ a, Den.subst σ b, Den.subst σ c]
  | .fn a b => by
    show (Den O _ a → Den O _ b) = (Den O δ (σ.ty a) → Den O δ (σ.ty b))
    rw [Den.subst σ a, Den.subst σ b]
  | .list a => congrArg List (Den.subst σ a)

/-- Lean types for the type parameters and values for the free variables. -/
structure Valuation (O : Operators) where
  types : String → Type
  inhabited : ∀ n, Nonempty (types n)
  free : (x : Var) → Den O types x.ty

abbrev Valuation.den (v : Valuation O) := Den O v.types

/-- A constant has one value for each choice of its type parameters. -/
structure Constant (O : Operators) where
  name : String
  scheme : Ty
  value : (δ : String → Type) → (∀ n, Nonempty (δ n)) → Den O δ scheme

def Constant.assign (c : Constant O) (args : List Ty) : Subst := {types := c.scheme.vars.zip args}
def Constant.type (c : Constant O) (args : List Ty) : Ty := (c.assign args).ty c.scheme
def Constant.at (c : Constant O) (v : Valuation O) (args : List Ty) : v.den (c.type args) :=
  cast (Den.subst _ _) (c.value (fun n => v.den ((c.assign args).ty (.param n)))
    fun n => Den.nonempty v.inhabited ((c.assign args).ty (.param n)))

/-- Values of the bound variables, innermost first. -/
def Env (v : Valuation O) : List Ty → Type
  | [] => Unit
  | a :: Γ => v.den a × Env v Γ

inductive Index : List Ty → Ty → Type where
  | here : Index (a :: Γ) a
  | there (i : Index Γ a) : Index (b :: Γ) a

def Index.pos : Index Γ a → Nat
  | .here => 0
  | .there i => i.pos + 1

def Index.get {v : Valuation O} : Index Γ a → Env v Γ → v.den a
  | .here, e => e.1
  | .there i, e => i.get e.2

/-- `Denotes T v e t a x`: the source term `t` has type `a` and value `x`. -/
inductive Denotes (T : List (Constant O)) (v : Valuation O) :
    {Γ : List Ty} → Env v Γ → Term → (a : Ty) → v.den a → Prop where
  | free {Γ} {e : Env v Γ} (x : Var) : Denotes T v e (.free x) x.ty (v.free x)
  | bound {Γ a} {e : Env v Γ} (i : Index Γ a) : Denotes T v e (.bound i.pos a) a (i.get e)
  | builtin {Γ} {e : Env v Γ} {c : Constant O} (h : c ∈ T) (args : List Ty) :
      Denotes T v e (.const c.name (c.type args)) (c.type args) (c.at v args)
  | declared {Γ} {e : Env v Γ} {c : Constant O} (h : c ∈ T) (args : List Ty) :
      Denotes T v e (.declared c.name c.scheme (c.type args)) (c.type args) (c.at v args)
  | app {Γ a b} {e : Env v Γ} {t u : Term} {f : v.den a → v.den b} {x : v.den a} :
      Denotes T v e t (.fn a b) f → Denotes T v e u a x → Denotes T v e (.app t u) b (f x)
  | lam {Γ a b} {e : Env v Γ} {t : Term} {f : v.den a → v.den b} :
      (∀ x : v.den a, Denotes T v (Γ := a :: Γ) (x, e) t b (f x)) →
      Denotes T v e (.lam a t) (.fn a b) f

/-- The source proposition is true for all types and free variables. -/
def Holds (T : List (Constant O)) (t : Term) : Prop :=
  ∀ v : Valuation O, ∃ p : Prop, Denotes T v (Γ := []) () t .bool p ∧ p

/-- The source proposition means `P`. -/
def Means (T : List (Constant O)) (t : Term) (P : Valuation O → Prop) : Prop :=
  ∀ v : Valuation O, Denotes T v (Γ := []) () t .bool (P v)

/- Uniqueness of meanings. -/

private theorem mem_vars_fn {n : String} {a b : Ty} (h : n ∈ (a.vars ++ b.vars).eraseDups) :
    n ∈ a.vars ∨ n ∈ b.vars := List.mem_append.mp (List.mem_eraseDups.mp h)

private theorem agree {σ τ : Subst} : ∀ a : Ty, σ.ty a = τ.ty a → ∀ n ∈ a.vars,
    σ.ty (.param n) = τ.ty (.param n)
  | .param _, h, _, m => by cases List.mem_singleton.mp m; exact h
  | .fn a b, h, n, m => by
    injection h with h₁ h₂
    exact (mem_vars_fn m).elim (agree a h₁ n) (agree b h₂ n)
  | .binary _ a b, h, n, m => by
    injection h with _ h₁ h₂
    exact (mem_vars_fn m).elim (agree a h₁ n) (agree b h₂ n)
  | .ternary _ a b c, h, n, m => by
    injection h with _ h₁ h₂ h₃
    exact (List.mem_append.mp (List.mem_eraseDups.mp m)).elim
      (fun p => (mem_vars_fn p).elim (agree a h₁ n) (agree b h₂ n)) (agree c h₃ n)
  | .list a, h, n, m => by injection h with h; exact agree a h n m
  | .bool, _, _, m | .nat, _, _, m | .named _, _, _, m => nomatch m

private theorem lookup_zip {n : String} : ∀ (l : List String) (args : List Ty), n ∉ l →
    (l.zip args).lookup n = none
  | [], _, _ | _ :: _, [], _ => by simp
  | m :: l, a :: args, h => by
    have hm : (n == m) = false := decide_eq_false fun e => h (e ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup_cons, hm]
    exact lookup_zip l args fun k => h (List.mem_cons_of_mem _ k)

private theorem Constant.unique (c : Constant O) (v : Valuation O) {args args' : List Ty}
    (h : c.type args = c.type args') :
    (⟨_, c.at v args⟩ : (a : Ty) × v.den a) = ⟨_, c.at v args'⟩ := by
  have e : (fun n => (c.assign args).ty (.param n)) = fun n => (c.assign args').ty (.param n) := by
    funext n
    by_cases m : n ∈ c.scheme.vars
    · exact agree c.scheme h n m
    · simp [Constant.assign, Subst.ty, lookup_zip _ _ m]
  refine Sigma.ext h ?_
  refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
  have key : ∀ (f g : String → Ty), f = g → HEq
      (c.value (fun n => v.den (f n)) fun n => Den.nonempty v.inhabited (f n))
      (c.value (fun n => v.den (g n)) fun n => Den.nonempty v.inhabited (g n)) := by
    rintro f _ rfl; rfl
  exact key _ _ e

private theorem Index.unique {v : Valuation O} : ∀ {Γ : List Ty} {a b : Ty} (i : Index Γ a) (j : Index Γ b)
    (e : Env v Γ), i.pos = j.pos → (⟨a, i.get e⟩ : (a : Ty) × v.den a) = ⟨b, j.get e⟩
  | _, _, _, .here, .here, _, _ => rfl
  | _, _, _, .there i, .there j, e, h => Index.unique i j e.2 (Nat.succ.inj h)
  | _, _, _, .here, .there _, _, h | _, _, _, .there _, .here, _, h => nomatch h

private theorem named_unique : ∀ {T : List (Constant O)}, (T.map (·.name)).Nodup →
    ∀ {c d}, c ∈ T → d ∈ T → c.name = d.name → c = d
  | [], _, _, _, h, _, _ => nomatch h
  | k :: T, H, c, d, hc, hd, e => by
    obtain ⟨H₁, H₂⟩ := List.nodup_cons.mp H
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨d, hd', e.symm⟩) H₁
    · exact absurd (List.mem_map.mpr ⟨c, hc', e⟩) H₁
    · exact named_unique H₂ hc' hd' e

/-- A source term has at most one type and value. -/
theorem Denotes.unique {T : List (Constant O)} (names : (T.map (·.name)).Nodup) {v : Valuation O}
    {Γ : List Ty} {e : Env v Γ} {t : Term} {a b : Ty} {x : v.den a} {y : v.den b}
    (h : Denotes T v e t a x) (k : Denotes T v e t b y) :
    (⟨a, x⟩ : (a : Ty) × v.den a) = ⟨b, y⟩ := by
  induction h generalizing b with
  | free => cases k; rfl
  | @bound Γ a e i =>
    generalize hs : Term.bound i.pos a = s at k
    cases k <;> try contradiction
    rename_i j
    injection hs with hj
    exact Index.unique i j e hj
  | @builtin Γ e c hc args =>
    generalize hs : Term.const c.name (c.type args) = s at k
    cases k <;> try contradiction
    rename_i d hd args'
    injection hs with h₁ h₂
    cases named_unique names hc hd h₁
    exact c.unique v h₂
  | @declared Γ e c hc args =>
    generalize hs : Term.declared c.name c.scheme (c.type args) = s at k
    cases k <;> try contradiction
    rename_i d hd args'
    injection hs with h₁ _ h₂
    cases named_unique names hc hd h₁
    exact c.unique v h₂
  | app _ _ ih₁ ih₂ =>
    cases k with
    | app k₁ k₂ => cases ih₁ k₁; cases ih₂ k₂; rfl
  | @lam Γ a b e t f _ ih =>
    cases k with
    | @lam _ _ b' _ _ g k =>
      obtain ⟨x₀⟩ := Den.nonempty (O := O) v.inhabited a
      have := congrArg Sigma.fst (ih x₀ (k x₀))
      cases this
      have : f = g := funext fun x => eq_of_heq (Sigma.mk.inj (ih x (k x))).2
      cases this; rfl

/-- A certified Lean proposition is true exactly when the source is. -/
theorem Means.iff {T : List (Constant O)} (names : (T.map (·.name)).Nodup) {t : Term}
    {P : Valuation O → Prop} (h : Means T t P) : Holds T t ↔ ∀ v, P v := by
  refine ⟨fun H v => ?_, fun H v => ⟨P v, h v, H v⟩⟩
  obtain ⟨p, hp, k⟩ := H v
  have : p = P v := eq_of_heq (Sigma.mk.inj (hp.unique names (h v))).2
  exact this ▸ k

theorem Means.holds {T : List (Constant O)} {t : Term} {P : Valuation O → Prop} (h : Means T t P)
    (k : ∀ v, P v) : Holds T t := fun v => ⟨P v, h v, k v⟩

/- Typed terms, which connect a source term to a Lean value by computation. -/

inductive Code (T : List (Constant O)) : List Ty → Ty → Type 1 where
  | free {Γ} (x : Var) : Code T Γ x.ty
  | bound {Γ a} (i : Index Γ a) : Code T Γ a
  | builtin {Γ} (c : Constant O) (h : c ∈ T) (args : List Ty) : Code T Γ (c.type args)
  | declared {Γ} (c : Constant O) (h : c ∈ T) (args : List Ty) : Code T Γ (c.type args)
  | app {Γ a b} (f : Code T Γ (.fn a b)) (x : Code T Γ a) : Code T Γ b
  | lam {Γ b} (a : Ty) (t : Code T (a :: Γ) b) : Code T Γ (.fn a b)

variable {T : List (Constant O)}

def Code.source : Code T Γ a → Term
  | .free x => .free x
  | .bound i => .bound i.pos a
  | .builtin c _ args => .const c.name (c.type args)
  | .declared c _ args => .declared c.name c.scheme (c.type args)
  | .app f x => .app f.source x.source
  | .lam a t => .lam a t.source

def Code.value (v : Valuation O) : Code T Γ a → Env v Γ → v.den a
  | .free x, _ => v.free x
  | .bound i, e => i.get e
  | .builtin c _ args, _ | .declared c _ args, _ => c.at v args
  | .app f x, e => f.value v e (x.value v e)
  | .lam _ t, e => fun x => t.value v (x, e)

theorem Code.denotes (v : Valuation O) : ∀ {Γ : List Ty} {a : Ty} (c : Code T Γ a) (e : Env v Γ),
    Denotes T v e c.source a (c.value v e)
  | _, _, .free x, _ => .free x
  | _, _, .bound i, _ => .bound i
  | _, _, .builtin _ h args, _ => .builtin h args
  | _, _, .declared _ h args, _ => .declared h args
  | _, _, .app f x, e => .app (f.denotes v e) (x.denotes v e)
  | _, _, .lam _ t, e => .lam fun x => t.denotes v (x, e)

theorem Code.means (c : Code T [] .bool) : Means T c.source fun v => c.value v () :=
  fun v => c.denotes v ()

end Hol2Lean.Meaning
