import Hol2Lean.Logic

/- Denotational interface for extensional models of the typed lambda calculus.
   Neither the stack machine nor the proof renderer occurs in the model. -/
namespace Hol2Lean

def Term.typed (ctx : List Ty) : Term → Bool
  | .free _ => true
  | .bound i a => ctx[i]? == some a
  | .lam a t => typed (a :: ctx) t
  | .app f x => typed ctx f && typed ctx x && (f.apply x).isOk
  | .const n a => (constant n a).isOk
  | .declared _ scheme a => (scheme.instanceArgs a).isOk
  | .defined _ _ t => t.typed ctx

def Seq.typed (s : Seq) : Bool :=
  (s.goal :: s.hyps).all (fun t => t.typed [] && t.ty == .bool)

def Subst.typed (σ : Subst) : Bool :=
  σ.terms.all (fun (v,t) => t.typed [] && v.ty == t.ty)

/-- Worlds assign nonempty domains to type parameters and elements to free
    variables. Values can be tagged by their domain. The local environment
    maps bound indices to values, independently of variable names. -/
structure Algebra where
  World : Type 1
  valuations : Nonempty World
  Value : Type 1
  dummy : Value
  domain : World → Ty → Value → Prop
  inhabited : ∀ w a, ∃ x, domain w a x
  free : World → Var → Value
  symbol : World → String → Ty → Value
  apply : Value → Value → Value
  lambda : World → Ty → (Value → Value) → Value
  holds : Value → Prop

private def pushVal {D : Type 1} (x : D) (ρ : Nat → D) : Nat → D
  | 0 => x
  | i+1 => ρ i

def Algebra.eval (A : Algebra) (w : A.World) (ρ : Nat → A.Value) : Term → A.Value
  | .free v => A.free w v
  | .bound i _ => ρ i
  | .const n a | .declared n _ a => A.symbol w n a
  | .defined _ _ t => A.eval w ρ t
  | .app f x => A.apply (A.eval w ρ f) (A.eval w ρ x)
  | .lam a t => A.lambda w a (fun x => A.eval w (pushVal x ρ) t)

def Algebra.val (A : Algebra) (w : A.World) := A.eval w (fun _ => A.dummy)

private theorem push_agree {D : Type 1} {ρ σ : Nat → D} (x : D) {n : Nat}
    (h : ∀ i, i < n → ρ i = σ i) : ∀ i, i < n+1 → pushVal x ρ i = pushVal x σ i
  | 0, _ => rfl
  | i+1, hi => h i (Nat.lt_of_succ_lt_succ hi)

private theorem Algebra.agree (A : Algebra) (w : A.World) :
    ∀ (t : Term) (ctx : List Ty) (ρ σ : Nat → A.Value), t.typed ctx →
      (∀ i, i < ctx.length → ρ i = σ i) → A.eval w ρ t = A.eval w σ t
  | .free _, _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _, _ | .declared .., _, _, _, _, _ => rfl
  | .defined _ _ t, ctx, ρ, σ, h, e => A.agree w t ctx ρ σ h e
  | .bound i _, _, _, _, h, e =>
    (List.getElem?_eq_some_iff.mp (eq_of_beq h)).elim fun hi _ => e i hi
  | .app f x, ctx, ρ, σ, h, e =>
    let ok := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    let res := congr (congrArg A.apply (A.agree w f ctx ρ σ ok.1 e)) (A.agree w x ctx ρ σ ok.2 e)
    res
  | .lam a b, ctx, _, _, h, e =>
    congrArg (A.lambda w a) (funext fun x =>
      A.agree w b (a::ctx) _ _ h (push_agree x e))

private theorem Algebra.closed (A : Algebra) (w : A.World) (ρ : Nat → A.Value)
    (t : Term) (h : t.typed []) : A.eval w ρ t = A.val w t :=
  A.agree w t [] _ _ h fun _ hi => False.elim (Nat.not_lt_zero _ hi)

/-- Substitution for a bound variable agrees with extending the environment.
    The image is closed with respect to bound indices, even under lambdas. -/
private theorem Algebra.openEval (A : Algebra) (w : A.World) (x : Term) (hx : x.typed []) :
    ∀ (b : Term) (k : Nat) (ρ σ : Nat → A.Value),
      (∀ i, σ i = if i == k then A.val w x else ρ i) →
      A.eval w ρ (Term.openAt x k b) = A.eval w σ b
  | .free _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ | .declared .., _, _, _, _ => rfl
  | .defined _ _ t, k, ρ, σ, h => A.openEval w x hx t k ρ σ h
  | .bound i a, k, ρ, _, h =>
    if e : i == k then
      (congrArg (A.eval w ρ) (ite_eq_left e : (if i == k then x else .bound i a) = x)).trans
        ((A.closed w ρ x hx).trans ((h i).trans (ite_eq_left e)).symm)
    else
      (congrArg (A.eval w ρ) (ite_eq_right e : (if i == k then x else .bound i a) = .bound i a)).trans
        ((h i).trans (ite_eq_right e)).symm
  | .app f t, k, ρ, σ, h =>
    let res := congr (congrArg A.apply (A.openEval w x hx f k ρ σ h)) (A.openEval w x hx t k ρ σ h)
    res
  | .lam a t, k, ρ, σ, h =>
    congrArg (A.lambda w a) (funext fun y =>
      A.openEval w x hx t (k+1) (pushVal y ρ) (pushVal y σ) fun
        | 0 => rfl
        | i+1 => h i)

/-- The algebraic laws are local. In particular beta evaluates the body
    with one new environment entry. Reindexing need only specify the
    interpretation of types and atoms, never a theorem or a composite term. -/
structure Model extends Algebra where
  eq : ∀ w x y, (Term.eq x y).typed [] →
    (holds (toAlgebra.val w (Term.eq x y)) ↔ toAlgebra.val w x = toAlgebra.val w y)
  boolExt : ∀ w p q, p.ty = Ty.bool → q.ty = Ty.bool →
    p.typed [] → q.typed [] →
    (holds (toAlgebra.val w p) ↔ holds (toAlgebra.val w q)) →
    toAlgebra.val w p = toAlgebra.val w q
  update : World → Var → Value → World
  updateFree : ∀ w v x u, domain w v.ty x →
    free (update w v x) u = if v == u then x else free w u
  updateSymbol : ∀ w v x n a, domain w v.ty x → symbol (update w v x) n a = symbol w n a
  updateLambda : ∀ w v x a, domain w v.ty x → lambda (update w v x) a = lambda w a
  ext : ∀ w a f g, (∀ x, domain w a x → f x = g x) → lambda w a f = lambda w a g
  applyLambda : ∀ w a b x, (Term.app (.lam a b) x).typed [] →
    toAlgebra.val w (.app (.lam a b) x) =
    toAlgebra.eval w (pushVal (toAlgebra.val w x) (fun _ => dummy)) b
  reindex : World → Subst → World
  freeSubst : ∀ w σ v, σ.typed →
    free (reindex w σ) v = toAlgebra.val w (σ.term (.free v))
  symbolSubst : ∀ w σ n a, σ.typed →
    symbol (reindex w σ) n a = symbol w n (σ.ty a)
  lambdaSubst : ∀ w σ a, σ.typed →
    lambda (reindex w σ) a = lambda w (σ.ty a)

namespace Model

private theorem closeEval (M : Model) (w : M.World) (v : Var) (x : M.Value)
    (dx : M.domain w v.ty x) :
    ∀ (t : Term) (ctx : List Ty) (ρ σ : Nat → M.Value), t.typed ctx →
      ρ ctx.length = x → (∀ i, i < ctx.length → ρ i = σ i) →
      M.eval w ρ (Term.close v ctx.length t) = M.eval (M.update w v x) σ t
  | .free u, ctx, ρ, _, _, atX, _ =>
    let right := M.updateFree w v x u dx
    if e : v == u then
      (congrArg (M.eval w ρ)
        (ite_eq_left e : (if v == u then Term.bound ctx.length v.ty else .free u) =
          .bound ctx.length v.ty)).trans (atX.trans (right.trans (ite_eq_left e)).symm)
    else
      (congrArg (M.eval w ρ)
        (ite_eq_right e : (if v == u then Term.bound ctx.length v.ty else .free u) =
          .free u)).trans (right.trans (ite_eq_right e)).symm
  | .bound i _, _, _, _, h, _, eqs =>
    (List.getElem?_eq_some_iff.mp (eq_of_beq h)).elim fun hi _ => eqs i hi
  | .const n a, _, _, _, _, _, _ | .declared n _ a, _, _, _, _, _, _ =>
    (M.updateSymbol w v x n a dx).symm
  | .defined _ _ t, ctx, ρ, σ, h, atX, eqs => M.closeEval w v x dx t ctx ρ σ h atX eqs
  | .app f u, ctx, ρ, σ, h, atX, eqs =>
    let ok := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    let res := congr (congrArg M.apply (M.closeEval w v x dx f ctx ρ σ ok.1 atX eqs))
      (M.closeEval w v x dx u ctx ρ σ ok.2 atX eqs)
    res
  | .lam a b, ctx, ρ, σ, h, atX, eqs =>
    let res := congr (M.updateLambda w v x a dx).symm (funext fun y =>
      M.closeEval w v x dx b (a::ctx) (pushVal y ρ) (pushVal y σ) h atX (push_agree y eqs))
    res

private theorem closeFresh (v : Var) :
    ∀ (t : Term) (k : Nat), v ∉ t.freeVars → Term.close v k t = t
  | .free _, _, h => ite_eq_right (fun e => h (List.mem_singleton.mpr (eq_of_beq e)))
  | .bound _ _, _, _ => rfl
  | .const _ _, _, _ | .declared .., _, _ => rfl
  | .defined i args t, k, h => congrArg (Term.defined i args) (closeFresh v t k h)
  | .app f x, k, h =>
    let l := closeFresh v f k (fun e => h (List.mem_eraseDups.mpr (List.mem_append_left _ e)))
    let r := closeFresh v x k (fun e => h (List.mem_eraseDups.mpr (List.mem_append_right _ e)))
    let res := congr (congrArg Term.app l) r
    res
  | .lam a b, k, h => congrArg (Term.lam a) (closeFresh v b (k+1) h)

theorem unchanged (M : Model) (w : M.World) (v : Var) (x : M.Value) (t : Term)
    (dx : M.domain w v.ty x) (h : t.typed []) (hf : v ∉ t.freeVars) :
    M.val (M.update w v x) t = M.val w t :=
  let ρ := fun _ => x
  (M.closeEval w v x dx t [] ρ (fun _ => M.dummy) h rfl
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))).symm.trans
      ((congrArg (M.eval w ρ) (closeFresh v t 0 hf)).trans (M.toAlgebra.closed w ρ t h))

theorem abstraction (M : Model) (w : M.World) (v : Var) (t : Term) (h : t.typed []) :
    M.val w (t.abstractVar v) = M.lambda w v.ty (fun x => M.val (M.update w v x) t) :=
  M.ext w v.ty _ _ fun x dx =>
    M.closeEval w v x dx t [] (pushVal x (fun _ => M.dummy)) (fun _ => M.dummy) h rfl
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

theorem application (M : Model) (w : M.World) (f x : Term) (_ : (Term.app f x).typed []) :
    M.val w (.app f x) = M.apply (M.val w f) (M.val w x) := rfl

theorem beta (M : Model) (w : M.World) (a : Ty) (b x : Term)
    (h : (Term.app (.lam a b) x).typed []) :
    M.val w (.app (.lam a b) x) = M.val w (Term.openAt x 0 b) :=
  let hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  (M.applyLambda w a b x h).trans
    (M.toAlgebra.openEval w x hx b 0 (fun _ => M.dummy)
      (pushVal (M.val w x) (fun _ => M.dummy)) (fun | 0 => rfl | _+1 => rfl)).symm

private theorem imageTyped (σ : Subst) (h : σ.typed) (v : Var) :
    ((σ.terms.lookup v).getD (.free v)).typed [] :=
  match e : σ.terms.lookup v with
  | none => rfl
  | some t =>
    (List.lookup_eq_some_iff.mp e).elim fun l hl => hl.elim fun r hr =>
      have mem : (v,t) ∈ σ.terms := hr.1.symm ▸ List.mem_append_right l
        (List.mem_cons_self (a := (v,t)) (l := r))
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h (v,t) mem)).1

private theorem reindexEval (M : Model) (w : M.World) (σ : Subst) (h : σ.typed) :
    ∀ (t : Term) (ρ : Nat → M.Value),
      M.eval (M.reindex w σ) ρ t = M.eval w ρ (σ.term t)
  | .free v, ρ =>
    (M.freeSubst w σ v h).trans (M.toAlgebra.closed w ρ (σ.term (.free v))
      (imageTyped σ h {v with ty := σ.ty v.ty})).symm
  | .bound _ _, _ => rfl
  | .const n a, _ | .declared n _ a, _ => M.symbolSubst w σ n a h
  | .defined _ _ t, ρ => M.reindexEval w σ h t ρ
  | .app f x, ρ =>
    let res := congr (congrArg M.apply (M.reindexEval w σ h f ρ)) (M.reindexEval w σ h x ρ)
    res
  | .lam a b, ρ =>
    let res := congr (M.lambdaSubst w σ a h)
      (funext fun x => M.reindexEval w σ h b (pushVal x ρ))
    res

theorem substitution (M : Model) (w : M.World) (σ : Subst) (t : Term) (h : σ.typed)
    (_ : t.typed []) : M.val (M.reindex w σ) t = M.val w (σ.term t) :=
  M.reindexEval w σ h t _

def TrueAt (M : Model) (w : M.World) (t : Term) := M.holds (M.val w t)
def AllAt (M : Model) (w : M.World) (hs : List Term) :=
  ∀ t, t ∈ hs → M.TrueAt w t

def Valid (M : Model) (s : Seq) :=
  ∀ w, M.AllAt w s.hyps → M.TrueAt w s.goal

/-- Definitions are transparent abbreviations. No model extension axiom is needed,
    even at a polymorphic instance or under a binder. -/
theorem definition (M : Model) (d : Definition) (σ : Subst) (w : M.World)
    (ρ : Nat → M.Value) :
    M.eval w ρ (σ.term d.lhs) = M.eval w ρ (σ.term d.body) := rfl

end Model

/-- A sequent proved relative to the article's imports. -/
abbrev Inputs (M : Model) (Γ : List Seq) := ∀ i, i ∈ Γ → M.Valid i

def Proves (Γ : List Seq) (s : Seq) : Prop :=
  ∀ M : Model, Inputs M Γ → M.Valid s

end Hol2Lean
