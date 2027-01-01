import Hol2Lean.Candle.Theory

namespace Hol2Lean.Candle.Inputs

theorem eqSym (α : Type u) (x y : α) : (x = y) = (y = x) :=
  propext ⟨Eq.symm, Eq.symm⟩

theorem andImp (p q r : Prop) : (p → q → r) = (p ∧ q → r) :=
  propext ⟨fun f h => f h.1 h.2, fun f a b => f ⟨a,b⟩⟩

theorem impCongr (p q r s : Prop) (h : p = q ∧ (q → r = s)) :
    (p → r) = (q → s) :=
  propext ⟨fun f b => Eq.mp (h.2 b) (f (Eq.mpr h.1 b)), fun f a =>
    let b := Eq.mp h.1 a
    Eq.mpr (h.2 b) (f b)⟩

theorem pairEq (α : Type u) (β : Type v) (x : α) (y : β) (a : α) (b : β) :
    ((x,y) = (a,b)) = (x = a ∧ y = b) :=
  propext ⟨Prod.mk.inj, fun h => congr (congrArg Prod.mk h.1) h.2⟩

theorem andClauses (p : Prop) : (True ∧ p) = p ∧ (p ∧ True) = p ∧
    (False ∧ p) = False ∧ (p ∧ False) = False ∧ (p ∧ p) = p :=
  ⟨propext ⟨And.right, fun h => ⟨True.intro,h⟩⟩, propext ⟨And.left, fun h => ⟨h,True.intro⟩⟩,
   eq_false And.left, eq_false And.right, propext ⟨And.left, fun h => ⟨h,h⟩⟩⟩

theorem negation : (∀ p : Prop, (¬¬p) = p) ∧ (¬True) = False ∧ (¬False) = True :=
  ⟨fun _ => propext ⟨Classical.byContradiction,fun a f => f a⟩,
   eq_false (fun h => h True.intro),eq_true id⟩

theorem eqClauses (p : Prop) : (True = p) = p ∧ (p = True) = p ∧
    (False = p) = (¬p) ∧ (p = False) = (¬p) :=
  ⟨propext ⟨fun h => Eq.mp h True.intro, fun h => (eq_true h).symm⟩,
   propext ⟨fun h => Eq.mpr h True.intro, eq_true⟩,
   propext ⟨fun h => Eq.mpr h, fun h => (eq_false h).symm⟩,
   propext ⟨fun h => Eq.mp h, eq_false⟩⟩

theorem impClauses (p : Prop) : (True → p) = p ∧ (p → True) = True ∧
    (False → p) = True ∧ (p → p) = True ∧ (p → False) = (¬p) :=
  ⟨propext ⟨fun f => f True.intro, fun a _ => a⟩, eq_true (fun _ => True.intro),
   eq_true False.elim, eq_true id, rfl⟩

theorem validSignature (o : Operations) (preserves : PreservesTheory o)
    (defs : Context) (h : CONTEXT o defs) : StdSig (sigOf o defs) :=
  (preserves initCtxt defs h (initTheoryOk o)).2.2

-- holKernelProof.term_type
theorem termTypeOk (o : Operations) (preserves : PreservesTheory o)
    (defs : Context) (t : Term) (h : CONTEXT o defs ∧ TERM o defs t) :
    termType t = typeof t ∧ TYPE o defs (termType t) :=
  let ht := TermOk.inspect (validSignature o preserves defs h.1) h.2
  let eq := (inspectType ht.1).2.1
  ⟨eq, eq.symm ▸ ht.2⟩

-- holKernelProof.safe_mk_eq_thm
theorem safeMkEqOk (o : Operations) (preserves : PreservesTheory o)
    (x y : Term) (s : Refs) (r : Exc Term HolExn) (s' : Refs) (defs : Context)
    (run : safeMkEq x y s = (r,s')) (h : TERM o defs x ∧ TERM o defs y ∧ STATE o defs s)
    (e : typeof x = typeof y) :
    s' = s ∧ (∀ t, r ≠ .failure t) ∧
      ∀ t, r = .success t → t = .comb (.comb (equal (termType x)) x) y ∧ TERM o defs t :=
  safeMkEq_spec (validSignature o preserves defs h.2.2.2.1) run h.1 h.2.1 e

theorem pairCases (α : Type u) (β : Type v) (p : α × β) :
    ∃ a b, p = (a,b) := ⟨p.1, p.2, rfl⟩

theorem excCases (α : Type u) (ε : Type v) (r : Exc α ε) :
    (∃ x, r = .success x) ∨ ∃ e, r = .failure e :=
  match r with
  | .success x => .inl ⟨x, rfl⟩
  | .failure e => .inr ⟨e, rfl⟩

def excCase (r : Exc α ε) (f : α → β) (g : ε → β) : β :=
  match r with
  | .success x => f x
  | .failure e => g e

def existsIn (p : α → Prop) (xs : List α) := ∃ x ∈ xs, p x
def every (p : α → Prop) (xs : List α) := ∀ x ∈ xs, p x
def listSet (xs : List α) (x : α) := x ∈ xs
def holds (x : α) (p : α → Prop) := p x


def bit1 (x : Nat) := 2*x + 1
def bit2 (x : Nat) := 2*x + 2
def numeral (x : Nat) := x

def combinS (f : α → β → γ) (g : α → β) (x : α) := f x (g x)
def compose (f : α → β) (g : γ → α) (x : γ) := f (g x)
def pairCase (p : α × β) (f : α → β → γ) := f p.1 p.2
def failure (ε : Type u) (α : Type v) (e : ε) : Exc α ε := .failure e

theorem existsDef (α : Type u) :
    @Exists α = fun p => ∀ q : Prop, (∀ x, p x → q) → q :=
  funext fun _ => propext ⟨fun h _ f => h.elim f, fun f => f _ (fun x hx => ⟨x,hx⟩)⟩

theorem orDef : Or = fun p q => ∀ r : Prop, (p → r) → (q → r) → r :=
  funext fun _ => funext fun _ =>
    propext ⟨fun h _ f g => h.elim f g, fun f => f _ Or.inl Or.inr⟩

theorem allEq (α : Type u) (p : α → Prop) (x : α) :
    (∀ y, y = x → p y) = p x :=
  propext ⟨fun h => h x rfl, fun h _ e => e.symm ▸ h⟩

theorem excInjective (α : Type u) (ε : Type v) :
    (∀ x y : α, (Exc.success (ε := ε) x = .success y) = (x = y)) ∧
    (∀ x y : ε, (Exc.failure (α := α) x = .failure y) = (x = y)) :=
  ⟨fun _ _ => propext ⟨Exc.success.inj, congrArg Exc.success⟩,
   fun _ _ => propext ⟨Exc.failure.inj, congrArg Exc.failure⟩⟩

theorem excDistinct (ε : Type u) (α : Type v) (e : ε) (x : α) :
    Exc.success x ≠ Exc.failure e := fun h => nomatch h

theorem excCaseEq (α : Type u) (β : Type v) (ε : Type w) :
    (∀ x (f : α → β) (g : ε → β), excCase (.success x) f g = f x) ∧
    (∀ e (f : α → β) (g : ε → β), excCase (.failure e) f g = g e) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem bindAt {σ : Type u} {α : Type v} {ε : Type w} {β : Type z}
    (p : Exc α ε × σ) (f : α → M σ β ε) (s : σ) :
    stExBind (fun _ => p) f s =
      pairCase p (fun r t => excCase r (fun x => f x t) (fun e => (.failure e,t))) :=
  match p with
  | (.success _, _) | (.failure _, _) => rfl

theorem bindDef (σ : Type u) (α : Type v) (ε : Type w) (β : Type z)
    (x : M σ α ε) (f : α → M σ β ε) :
    stExBind x f =
      fun s => pairCase (x s) (fun r t => excCase r (fun a => f a t) (fun e => (.failure e,t))) :=
  funext fun s => bindAt (x s) f s

theorem typeofDef :
    (∀ n ty, typeof (.var n ty) = ty) ∧ (∀ n ty, typeof (.const n ty) = ty) ∧
    (∀ f x, typeof (.comb f x) = codomain (typeof f)) ∧
    (∀ v b, typeof (.abs v b) = funTy (typeof v) (typeof b)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem orPerm (p q r : Prop) : ((p ∨ q) ∨ r) = (q ∨ (p ∨ r)) :=
  propext ⟨fun h => h.elim (fun h => h.elim (fun p => .inr (.inl p)) Or.inl)
    (fun r => .inr (.inr r)), fun h => h.elim (fun q => .inl (.inr q))
    (fun h => h.elim (fun p => .inl (.inl p)) Or.inr)⟩

theorem disjSyllogism (p q : Prop) (h : p ∨ q) (np : ¬p) : q :=
  h.elim (fun hp => (np hp).elim) id

theorem byContra (p : Prop) : (¬p → False) → p := Classical.byContradiction

theorem boolCases (p : Prop) : p = True ∨ p = False :=
  (Classical.em p).imp eq_true eq_false

theorem contrapositive (p q r : Prop) (h : (p → q = r) ∧ q) : ¬p ∨ r :=
  (Classical.em p).elim (fun a => .inr (Eq.mp (h.1 a) h.2)) Or.inl

theorem impOr (p q : Prop) : (p → q) = (¬p ∨ q) :=
  propext ⟨fun f => (Classical.em p).elim (fun h => .inr (f h)) Or.inl,
    fun h a => h.elim (fun np => (np a).elim) id⟩

theorem impOrSwap (p q : Prop) : (p → q) = (q ∨ ¬p) :=
  (impOr p q).trans (propext or_comm)

/-- HOL4 saves the whole conjunction. Prove all ten components so the
    article itself can perform the projection of the ninth component. -/
theorem provesRules (o : Operations) :
    (∀ h l r (thy : Theory) a x,
      (¬existsIn (o.freeIn (.var x a)) h) ∧ TypeOk thy.1.1 a ∧ Proves o (thy,h) (equation l r) →
      Proves o (thy,h) (equation (.abs (.var x a) l) (.abs (.var x a) r))) ∧
    (∀ p thy, TheoryOk thy ∧ HasType p boolTy ∧ TermOk thy.1 p → Proves o (thy,[p]) p) ∧
    (∀ t thy a x, TheoryOk thy ∧ TypeOk thy.1.1 a ∧ TermOk thy.1 t →
      Proves o (thy,[]) (equation (.comb (.abs (.var x a) t) (.var x a)) t)) ∧
    (∀ c d h k thy, Proves o (thy,h) c ∧ Proves o (thy,k) d →
      Proves o (thy,o.union (o.remove d h) (o.remove c k)) (equation c d)) ∧
    (∀ h k p p' q thy, Proves o (thy,h) (equation p q) ∧ Proves o (thy,k) p' ∧ o.aconv p p' →
      Proves o (thy,o.union h k) q) ∧
    (∀ c h (i : List (Term × Term)) (thy : Theory),
      (∀ s s', (s',s) ∈ i → ∃ x a, s = Term.var x a ∧ HasType s' a ∧ TermOk thy.1 s') ∧
      Proves o (thy,h) c → Proves o (thy,o.image (o.vsubst i) h) (o.vsubst i c)) ∧
    (∀ c h (thy : Theory) (i : List (HolType × HolType)),
      every (TypeOk thy.1.1) (i.map Prod.fst) ∧ Proves o (thy,h) c →
      Proves o (thy,o.image (o.inst i) h) (o.inst i c)) ∧
    (∀ h k l₁ l₂ r₁ r₂ thy,
      Proves o (thy,h) (equation l₁ r₁) ∧ Proves o (thy,k) (equation l₂ r₂) ∧
      welltyped (.comb l₁ l₂) →
      Proves o (thy,o.union h k) (equation (.comb l₁ l₂) (.comb r₁ r₂))) ∧
    (∀ t thy, TheoryOk thy ∧ TermOk thy.1 t → Proves o (thy,[]) (equation t t)) ∧
    (∀ c thy, TheoryOk thy ∧ thy.2 c → Proves o (thy,[]) c) :=
  ⟨fun _ _ _ _ _ _ h => .abs h.1 h.2.1 h.2.2,
   fun _ _ h => .assume h.1 h.2.1 h.2.2,
   fun _ _ _ _ h => .beta h.1 h.2.1 h.2.2,
   fun _ _ _ _ _ h => .deductAntisym h.1 h.2,
   fun _ _ _ _ _ _ h => .eqMp h.1 h.2.1 h.2.2,
   fun _ _ _ _ h => .inst h.1 h.2,
   fun _ _ _ _ h => .instType h.1 h.2,
   fun _ _ _ _ _ _ _ h => .mkComb h.1 h.2.1 h.2.2,
   fun _ _ h => .refl h.1 h.2,
   fun _ _ h => .axioms h.1 h.2⟩

end Hol2Lean.Candle.Inputs
