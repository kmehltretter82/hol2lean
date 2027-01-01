import Hol2Lean.Candle.Faithful.Library

/- Relations between Candle's Lean definitions and the forms HOL4 uses. -/
namespace Hol2Lean.Candle.Faithful
open Classical Standard

/- Orders. HOL4 derives its comparisons from the relations `type_lt` and
   `term_lt`. Lean computes the comparisons directly. -/

theorem compareName_eq {x y : MLString} : compareName x y = .eq ↔ x = y := by
  have inj : ∀ s t : List UInt8, s.map UInt8.toNat = t.map UInt8.toNat → s = t := by
    intro s
    induction s with
    | nil => intro t h; cases t <;> simp_all
    | cons a s ih =>
      intro t h
      cases t with
      | nil => simp at h
      | cons b t =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [UInt8.toNat_inj.mp h.1, ih t h.2]
  unfold compareName
  rw [Std.compare_eq_iff_eq]
  exact ⟨fun h => congrArg MLString.implode (inj _ _ h), fun h => h ▸ rfl⟩

theorem compareName_lt {x y : MLString} : compareName x y = .lt ↔ nameLt x y := by
  obtain ⟨s⟩ := x
  obtain ⟨t⟩ := y
  show compare (s.map UInt8.toNat) (t.map UInt8.toNat) = .lt ↔ stringLt s t
  induction s generalizing t with
  | nil => cases t <;> simp [stringLt]
  | cons a s ih =>
    cases t with
    | nil => simp [stringLt]
    | cons b t =>
      simp only [List.map_cons, List.compare_cons_cons, Ordering.then_eq_lt, Nat.compare_eq_lt,
        Nat.compare_eq_eq, ih, stringLt, charLt, UInt8.toNat_inj]

theorem next_eq {c d : Ordering} : next c d = .eq ↔ c = .eq ∧ d = .eq := by
  cases c <;> simp [next]

theorem next_lt {c d : Ordering} : next c d = .lt ↔ c = .lt ∨ (c = .eq ∧ d = .lt) := by
  cases c <;> simp [next]

theorem next_cond (c d : Ordering) : next c d = cond (¬c = .eq) c d := by
  cases c <;> simp [next, cond]

mutual
  theorem compareType_eq : ∀ a b, compareType a b = .eq ↔ a = b
    | .tyvar x, .tyvar y => by simp [compareType, compareName_eq]
    | .tyvar _, .tyapp .. | .tyapp .., .tyvar _ => by simp [compareType]
    | .tyapp x xs, .tyapp y ys => by simp [compareType, next_eq, compareName_eq, compareTypes_eq xs ys]
  theorem compareTypes_eq : ∀ xs ys, compareTypes xs ys = .eq ↔ xs = ys
    | [], [] | [], _ :: _ | _ :: _, [] => by simp [compareTypes]
    | x :: xs, y :: ys => by simp [compareTypes, next_eq, compareType_eq x y, compareTypes_eq xs ys]
end

theorem compareTypes_lt : ∀ xs ys, compareTypes xs ys = .lt ↔ llex typeLt xs ys
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [compareTypes, llex]
  | x :: xs, y :: ys => by simp [compareTypes, llex, next_lt, typeLt, compareType_eq, compareTypes_lt xs ys]

theorem typeLt_var {x y} : typeLt (.tyvar x) (.tyvar y) ↔ nameLt x y := by
  simp [typeLt, compareType, compareName_lt]

theorem typeLt_app {x y xs ys} :
    typeLt (.tyapp x xs) (.tyapp y ys) ↔ lex nameLt (llex typeLt) (x, xs) (y, ys) := by
  simp [typeLt, compareType, next_lt, compareName_lt, compareName_eq, compareTypes_lt, lex]

section
set_option linter.unusedSectionVars false
variable {P : HolType → HolType → Prop} (var : ∀ x y, nameLt x y → P (.tyvar x) (.tyvar y))
  (mixed : ∀ x y l, P (.tyvar x) (.tyapp y l))
  (app : ∀ x y xs ys, lex nameLt (llex P) (x, xs) (y, ys) → P (.tyapp x xs) (.tyapp y ys))
include var mixed app
mutual
  theorem typeLt_ind : ∀ a b, typeLt a b → P a b
    | .tyvar x, .tyvar y, h => var x y (typeLt_var.mp h)
    | .tyvar x, .tyapp y l, _ => mixed x y l
    | .tyapp .., .tyvar _, h => nomatch h
    | .tyapp x xs, .tyapp y ys, h =>
      app x y xs ys ((typeLt_app.mp h).imp id fun k => ⟨k.1, typesLt_ind xs ys k.2⟩)
  theorem typesLt_ind : ∀ xs ys, llex typeLt xs ys → llex P xs ys
    | [], _, h => h
    | _ :: _, [], h => h
    | x :: xs, y :: ys, h => h.imp (typeLt_ind x y) fun k => ⟨k.1, typesLt_ind xs ys k.2⟩
end
end

theorem compareTerm_eq : ∀ s t, compareTerm s t = .eq ↔ s = t
  | .var .., t | .const .., t => by
    cases t <;> simp [compareTerm, next_eq, compareName_eq, compareType_eq]
  | .comb f x, t | .abs f x, t => by
    cases t <;> simp [compareTerm, next_eq, compareTerm_eq f, compareTerm_eq x]

/-- One step of `term_lt`, with `R` for the subterms. -/
def termStep (R : Term → Term → Prop) : Term → Term → Prop
  | .var x a, .var y b | .const x a, .const y b => lex nameLt typeLt (x, a) (y, b)
  | .comb f x, .comb g y | .abs f x, .abs g y => lex R R (f, x) (g, y)
  | .var .., _ => True
  | _, .var .. => False
  | .const .., _ => True
  | _, .const .. => False
  | .comb .., _ => True
  | _, .comb .. => False

theorem termLt_cases (s t : Term) : termLt s t ↔ termStep termLt s t := by
  cases s <;> cases t <;>
    simp [termStep, termLt, typeLt, compareTerm, next_lt, compareName_lt, compareName_eq, compareTerm_eq, lex]

/-- A comparison is determined by where it is `eq` and where it is `lt`. -/
theorem ordering_of {c : α → α → Ordering} (eq : ∀ a b, c a b = .eq ↔ a = b) :
    c = toOrdering fun a b => c a b = .lt := by
  funext a b
  have e := eq a b
  unfold toOrdering
  cases h : c a b <;> simp_all

theorem ordav_cons (e : Bindings) (x y s t : Term) : ordav ((x, y) :: e) s t =
    cond (s = x) (cond (t = y) .eq .lt) (cond (t = y) .gt (ordav e s t)) := by
  by_cases h : s = x <;> by_cases k : t = y <;> simp [ordav, compareVar, cond, h, k]

/- Hypothesis lists. -/

theorem union_cons (a b : Term) (s t : List Term) : Standard.union (a :: s) (b :: t) =
    cond (orda [] a b = .eq) (a :: Standard.union s t)
      (cond (orda [] a b = .lt) (a :: Standard.union s (b :: t)) (b :: Standard.union (a :: s) t)) := by
  unfold Standard.union
  rw [merge]
  cases orda [] a b <;> simp [cond]

theorem union_nil_left (l : List Term) : Standard.union [] l = l := by simp [Standard.union, merge]
theorem union_nil_right (a : Term) (l : List Term) : Standard.union (a :: l) [] = a :: l := by
  simp [Standard.union, merge]

theorem remove_cons (x y : Term) (l : List Term) : remove x (y :: l) =
    cond (orda [] x y = .gt) (y :: remove x l) (cond (orda [] x y = .eq) l (y :: l)) := by
  unfold remove
  rw [removeOne]
  cases orda [] x y <;> simp [cond]

/- Names. -/

theorem genlist_const (c : α) (n : Nat) : genlist (const c) n = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show genlist (const c) n ++ [c] = _
    rw [ih, List.replicate_succ']

theorem primed_eq (n : MLString) (k : Nat) :
    primed n k = .implode (n.bytes ++ genlist (const 39) k) := by
  rw [genlist_const]
  induction k generalizing n with
  | zero => simp [primed]
  | succ k ih =>
    show primed (prime n) k = _
    rw [ih]
    simp [prime, List.replicate_succ]

theorem primes_spec (t : Term) (x : List UInt8) (a : HolType) :
    variantOf t x a = .implode (x ++ genlist (const 39) (primes t x a)) ∧
      ∀ j < primes t x a, freeIn (.var (.implode (x ++ genlist (const 39) j)) a) t := by
  have h := (variantSpec t (.implode x) a).2.choose_spec
  exact ⟨h.1.trans (primed_eq _ _), fun j hj => primed_eq (.implode x) j ▸ h.2 j hj⟩

theorem insert_eq (x : MLString) (l : List MLString) : Standard.insert x l = listInsert x l := by
  by_cases h : x ∈ l <;> simp [Standard.insert, listInsert, h]

theorem namesUnion_eq (l k : List MLString) : namesUnion l k = listUnion l k :=
  congrArg (fun f => l.foldr f k) (funext fun x => funext (insert_eq x))

theorem tyvarsList_eq : ∀ l, tyvarsList l = l.foldr (fun a k => listUnion (tyvars a) k) []
  | [] => rfl
  | a :: l => by rw [tyvarsList, namesUnion_eq, tyvarsList_eq l]; rfl

theorem less_eq (x y : MLString) : less x y = decide (stringLt x.bytes y.bytes) := by
  have h : compareName x y = .lt ↔ stringLt x.bytes y.bytes := compareName_lt
  unfold less
  by_cases k : stringLt x.bytes y.bytes
  · simp [k, h.mpr k]
  · simp [k, mt h.mp k]

theorem inOrder_eq (x : List UInt8) (l : List (List UInt8)) :
    inOrder (.implode x) (l.map .implode) = (inorderInsert x l).map .implode := by
  have below : (fun y => less y (.implode x)) ∘ MLString.implode = fun y => decide (stringLt y x) :=
    funext fun _ => less_eq _ _
  have above : less (.implode x) ∘ MLString.implode = fun y => decide (stringLt x y) :=
    funext fun _ => less_eq _ _
  simp only [inOrder, inorderInsert, filter, List.map_append, List.filter_map, List.map_cons,
    List.cons_append, List.nil_append, below, above]

theorem sortNames_eq (l : List MLString) :
    sortNames l = (stringSort (l.map MLString.bytes)).map .implode := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show inOrder x (sortNames l) = _
    rw [ih]
    exact inOrder_eq x.bytes _

/- Substitution and instantiation. -/

theorem lookup_eq (v d : Term) (i : Bindings) : Standard.lookup v d i = revAssocd v i d := by
  induction i with
  | nil => rfl
  | cons p i ih => by_cases h : p.2 = v <;> simp [Standard.lookup, revAssocd, h, ih]

theorem substVar_eq (v : MLString) (i : TySub) : substVar v i = revAssocd (.tyvar v) i (.tyvar v) := by
  have go : ∀ i : TySub, substVar v i = revAssocd (.tyvar v) i (.tyvar v) := by
    intro i
    induction i with
    | nil => rfl
    | cons p i ih =>
      obtain ⟨a, b⟩ := p
      cases b with
      | tyvar n => by_cases h : v = n <;> simp [substVar, revAssocd, h, ih, eq_comm]
      | tyapp => simp [substVar, revAssocd, ih]
  exact go i

theorem restrict_eq (v : Term) (i : Bindings) :
    restrict v i = filter (uncurry fun _ s => ¬s = v) i := by
  unfold restrict filter
  congr 1
  funext p
  exact decide_eq_decide.mpr Iff.rfl

theorem captures_eq (v t : Term) (i : Bindings) :
    captures v t i = true ↔ existsIn (uncurry fun s' s => freeIn v s' ∧ freeIn s t) i := by
  simp [captures, existsIn, uncurry]

theorem vsubst_abs (i : Bindings) (v t : Term) : vsubst i (.abs v t) =
    let j := filter (uncurry fun _ s => ¬s = v) i
    cond (existsIn (uncurry fun s' s => freeIn v s' ∧ freeIn s t) j)
      (let z := Term.var (variant (vsubst j t) (destVar v).1 (destVar v).2) (destVar v).2
       .abs z (vsubst ((z, v) :: j) t))
      (.abs v (vsubst j t)) := by
  rw [vsubst, restrict_eq]
  unfold underBinder
  by_cases h : captures v t (filter (uncurry fun _ s => ¬s = v) i) = true
  · simp only [h, cond, (captures_eq _ _ _).mp h, ite_true]
  · simp only [h, cond, mt (captures_eq _ _ _).mpr h, ite_false]
    rfl

theorem every_iff {P : α → Prop} {l : List α} : every P l ↔ ∀ x ∈ l, P x := Iff.rfl

theorem type_induct {P : HolType → Prop} (var : ∀ n, P (.tyvar n))
    (app : ∀ n l, (∀ a ∈ l, P a) → P (.tyapp n l)) : ∀ a, P a :=
  HolType.rec (motive_1 := P) (motive_2 := fun l => ∀ a ∈ l, P a) var (fun n l => app n l) nofun
    fun _ _ h hs _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (hs _)

theorem typesSize_eq : ∀ l, typesSize l = listSize typeSize l
  | [] => rfl
  | a :: l => by rw [typesSize, typesSize_eq l]; rfl

theorem llex_mono {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) : ∀ s t, llex R s t → llex S s t
  | [], _, k => k
  | _ :: _, [], k => k
  | a :: s, b :: t, k => k.imp (h a b) fun e => ⟨e.1, llex_mono h s t e.2⟩

theorem lex_mono {R R' : α → α → Prop} {S S' : β → β → Prop} (h : ∀ a b, R a b → R' a b)
    (k : ∀ a b, S a b → S' a b) (p q) (l : lex R S p q) : lex R' S' p q :=
  l.imp (h _ _) fun e => ⟨e.1, k _ _ e.2⟩

theorem termLt_ind {P : Term → Term → Prop}
    (h : ∀ s t, termStep (fun a b => termLt a b ∧ P a b) s t → P s t) : ∀ s t, termLt s t → P s t
  | .var .., t, k | .const .., t, k => h _ _ (by cases t <;> exact (termLt_cases _ _).mp k)
  | .comb f x, .comb g y, k | .abs f x, .abs g y, k =>
    h _ _ (((termLt_cases _ _).mp k).imp (fun j => ⟨j, termLt_ind h f g j⟩)
      fun e => ⟨e.1, e.2, termLt_ind h x y e.2⟩)
  | .comb .., .var .., k | .comb .., .const .., k | .comb .., .abs .., k | .abs .., .var .., k
  | .abs .., .const .., k | .abs .., .comb .., k => h _ _ ((termLt_cases _ _).mp k)

/-- The ten clauses of HOL4's `term_lt`, with `R` in the recursive places. -/
theorem termStep_rules {R P : Term → Term → Prop} (h :
    (∀ a b x y, lex nameLt typeLt (x, a) (y, b) → P (.var x a) (.var y b)) ∧
    (∀ a b x y, P (.var x a) (.const y b)) ∧ (∀ f g a x, P (.var x a) (.comb f g)) ∧
    (∀ f g a x, P (.var x a) (.abs f g)) ∧
    (∀ a b x y, lex nameLt typeLt (x, a) (y, b) → P (.const x a) (.const y b)) ∧
    (∀ f g a x, P (.const x a) (.comb f g)) ∧ (∀ f g a x, P (.const x a) (.abs f g)) ∧
    (∀ f x g y, lex R R (f, x) (g, y) → P (.comb f x) (.comb g y)) ∧
    (∀ f x g y, P (.comb f x) (.abs g y)) ∧
    (∀ f x g y, lex R R (f, x) (g, y) → P (.abs f x) (.abs g y))) :
    ∀ s t, termStep R s t → P s t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro s t k
  cases s <;> cases t
  all_goals first
    | exact False.elim k
    | exact h1 _ _ _ _ k
    | exact h2 _ _ _ _
    | exact h3 _ _ _ _
    | exact h4 _ _ _ _
    | exact h5 _ _ _ _ k
    | exact h6 _ _ _ _
    | exact h7 _ _ _ _
    | exact h8 _ _ _ _ k
    | exact h9 _ _ _ _
    | exact h10 _ _ _ _ k

theorem termStep_mono {R S : Term → Term → Prop} (h : ∀ a b, R a b → S a b) (s t : Term)
    (k : termStep R s t) : termStep S s t := by
  cases s <;> cases t <;> first | exact k | exact lex_mono h h _ _ k

theorem alphaPair_eq (e : Bindings) (s t : Term) : alphaPair e (s, t) ↔ alphaVars e s t := by
  induction e with
  | nil => exact Iff.rfl
  | cons p e ih => exact or_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ => ih)

theorem fresh_iff (n : MLString) (m : FMap MLString α) : Fresh n m ↔ ¬holds n (fdom m) :=
  ⟨fun h ⟨a, k⟩ => h a k, fun h a k => h ⟨a, k⟩⟩

theorem extends_eq :
    Extends = Rtc fun c d => ∃ u, c = u :: d ∧ Updates u d := by
  funext c d
  apply propext
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | cons u _ ih => exact .head ⟨_, rfl, u⟩ ih
  · intro h
    induction h with
    | refl => exact .refl _
    | head s _ ih =>
      obtain ⟨u, rfl, hu⟩ := s
      exact .cons hu ih

def freeTerms : Term → List Term
  | .comb f x => freeTerms f ++ freeTerms x
  | .abs _ t => freeTerms t
  | t => [t]

theorem free_mem {v : Term} : ∀ t, freeIn v t → v ∈ freeTerms t
  | .var .., h | .const .., h => List.mem_singleton.mpr h.symm
  | .comb f x, h => List.mem_append.mpr (h.imp (free_mem f) (free_mem x))
  | .abs _ t, h => free_mem t h.2

theorem comprehension_self {P : α → Prop} {x : α} (h : comprehension (fun y => (y, P y)) x) : P x := by
  obtain ⟨y, e⟩ := h
  have e := Prod.mk.inj e
  exact e.1 ▸ e.2 ▸ trivial

theorem freeFinite (t : Term) : finite (comprehension fun v => (v, freeIn v t)) :=
  ⟨freeTerms t, fun _ h => free_mem t (comprehension_self (P := fun v => freeIn v t) h)⟩

theorem freeNamesFinite (t : Term) (a : HolType) :
    finite (comprehension fun x => (x, freeIn (.var (.implode x) a) t)) :=
  ⟨(freeTerms t).map fun v => (destVar v).1.bytes, fun _ h =>
    List.mem_map.mpr ⟨_, free_mem t (comprehension_self (P := fun x => freeIn (.var (.implode x) a) t) h), rfl⟩⟩

theorem renamingSize : ∀ t {i}, Renaming i → sizeOfTerm (vsubst i t) = sizeOfTerm t
  | .var n a, _, h => by
    obtain ⟨x, b, e⟩ := h.value n a
    rw [vsubst, e]; rfl
  | .const .., _, _ => rfl
  | .comb f x, _, h => by rw [vsubst, sizeOfTerm, renamingSize f h, renamingSize x h]; rfl
  | .abs v t, i, h => by
    rw [vsubst]
    unfold underBinder
    split
    · exact congrArg (2 + ·) (renamingSize t ((h.restricted v).cons _ _ _))
    · exact congrArg (2 + ·) (renamingSize t (h.restricted v))

theorem instCore_comb (e : Bindings) (i : TySub) (f x : Term) : instCoreOf e i (.comb f x) =
    cond (isClash (instCoreOf e i f)) (instCoreOf e i f)
      (cond (isClash (instCoreOf e i x)) (instCoreOf e i x)
        (.result (.comb (instCoreOf e i f).value (instCoreOf e i x).value))) := by
  unfold instCoreOf
  rw [instCore]
  cases instCore i e f <;> cases instCore i e x <;> simp [instApp, cond, isClash, Result.value]

theorem instCore_abs (e : Bindings) (i : TySub) (v t : Term) :
    let x := (destVar v).1
    let a := (destVar v).2
    let b := typeSubst i a
    let first := instCoreOf ((v, .var x b) :: e) i t
    let y := variantOf (instCoreOf [] i t).value x.bytes b
    let second := instCoreOf ((.var y a, .var y b) :: e) i (vsubst [(.var y a, .var x a)] t)
    instCoreOf e i (.abs v t) = cond (isResult first) (.result (.abs (.var x b) first.value))
      (cond (¬clashed first = .var x b) first
        (cond (isResult second) (.result (.abs (.var y b) second.value)) second)) := by
  intro x a b first y second
  have step : instCoreOf e i (.abs v t) =
      instAbs i x a first (fun _ => instCoreOf [] i t)
        (fun y => instCoreOf ((.var y a, .var y b) :: e) i (vsubst [(.var y a, .var x a)] t)) := by
    unfold instCoreOf
    rw [instCore]
    rfl
  rw [step]
  cases h : first with
  | result u => simp [instAbs, cond, isResult, Result.value, after, b]
  | clash w =>
    by_cases k : w = .var x b
    · have : instAbs i x a (.clash w) (fun _ => instCoreOf [] i t)
          (fun y => instCoreOf ((.var y a, .var y b) :: e) i (vsubst [(.var y a, .var x a)] t)) =
          wrap (.var y b) second := ite_eq_left k
      rw [this]
      cases h : second <;> simp [wrap, cond, isResult, clashed, Result.value, k]
    · have : instAbs i x a (.clash w) (fun _ => instCoreOf [] i t)
          (fun y => instCoreOf ((.var y a, .var y b) :: e) i (vsubst [(.var y a, .var x a)] t)) =
          .clash w := ite_eq_right k
      rw [this]
      simp [cond, isResult, clashed, k]

theorem instCore_induct {P : Bindings → TySub → Term → Prop} (var : ∀ e i n a, P e i (.var n a))
    (const : ∀ e i n a, P e i (.const n a))
    (comb : ∀ e i f x, P e i x → P e i f → P e i (.comb f x))
    (abs : ∀ e i v t, (∀ d x y a, P d i (vsubst [(.var y a, .var x a)] t)) → (∀ d, P d i t) →
      P e i (.abs v t)) : ∀ e i t, P e i t := by
  have main : ∀ n t, depth t ≤ n → ∀ e i, P e i t := by
    intro n
    induction n with
    | zero =>
      intro t h e i
      cases t with
      | var | const => apply_assumption
      | comb | abs => simp [depth] at h
    | succ n ih =>
      intro t h e i
      cases t with
      | var | const => apply_assumption
      | comb f x =>
        simp only [depth, Nat.add_le_add_iff_right, Nat.max_le] at h
        exact comb _ _ _ _ (ih _ h.2 _ _) (ih _ h.1 _ _)
      | abs v t =>
        simp only [depth, Nat.add_le_add_iff_right] at h
        exact abs _ _ _ _ (fun d x y a => ih _ (Nat.le_trans (Nat.le_of_eq (renameDepth x y a t)) h) _ _)
          fun d => ih _ h _ _
  exact fun e i t => main _ t (Nat.le_refl _) e i

mutual
  def typeFold (f₀ : MLString → β) (f₁ : MLString → List HolType → List β → β) : HolType → β
    | .tyvar n => f₀ n
    | .tyapp n l => f₁ n l (typesFold f₀ f₁ l)
  def typesFold (f₀ : MLString → β) (f₁ : MLString → List HolType → List β → β) : List HolType → List β
    | [] => []
    | a :: l => typeFold f₀ f₁ a :: typesFold f₀ f₁ l
end

theorem typesFold_eq (f₀ : MLString → β) (f₁ : MLString → List HolType → List β → β) :
    ∀ l, typesFold f₀ f₁ l = l.map (typeFold f₀ f₁)
  | [] => rfl
  | a :: l => congrArg (typeFold f₀ f₁ a :: ·) (typesFold_eq f₀ f₁ l)

theorem absType_eq (n : MLString) (p : Term) : absType primitives n p = .tyapp n
    (((stringSort ((tvars p).map MLString.bytes)).map .implode).map .tyvar) :=
  congrArg (fun l : List MLString => HolType.tyapp n (l.map .tyvar)) (sortNames_eq (tvars p))

/- HOL4 writes strings as lists of character codes. -/

theorem funName : lit "fun" = .implode [UInt8.ofNat (id (bit2 (bit2 (bit2 (bit1 (bit1 (bit2 Nat.zero))))))), UInt8.ofNat (id (bit1 (bit2
    (bit2 (bit1 (bit2 (bit2 Nat.zero))))))), UInt8.ofNat (id (bit2 (bit2 (bit2 (bit2 (bit1 (bit2
    Nat.zero)))))))] := by decide
theorem boolName : lit "bool" = .implode [UInt8.ofNat (id (bit2 (bit2 (bit1 (bit1 (bit1 (bit2 Nat.zero))))))), UInt8.ofNat (id (bit1 (bit1
    (bit1 (bit1 (bit2 (bit2 Nat.zero))))))), UInt8.ofNat (id (bit1 (bit1 (bit1 (bit1 (bit2 (bit2
    Nat.zero))))))), UInt8.ofNat (id (bit2 (bit1 (bit2 (bit2 (bit1 (bit2 Nat.zero)))))))] := by decide
theorem eqName : lit "=" = .implode [UInt8.ofNat (id (bit1 (bit2 (bit2 (bit2 (bit2 Nat.zero))))))] := by decide
theorem schemeName : lit "A" = .implode [UInt8.ofNat (id (bit1 (bit2 (bit1 (bit1 (bit1 (bit1 Nat.zero)))))))] := by decide
theorem absName : lit "a" = .implode [UInt8.ofNat (id (bit1 (bit2 (bit1 (bit1 (bit1 (bit2 Nat.zero)))))))] := by decide
theorem repName : lit "r" = .implode [UInt8.ofNat (id (bit2 (bit2 (bit1 (bit1 (bit2 (bit2 Nat.zero)))))))] := by decide

theorem funFold (a b : HolType) : HolType.tyapp (lit "fun") [a, b] = funTy a b := rfl
theorem boolFold : HolType.tyapp (lit "bool") [] = boolTy := rfl

/-- Replace character codes by the names that Candle's Lean definitions use. -/
macro "names" : tactic => `(tactic| simp only [← funName, ← boolName, ← eqName, ← schemeName, ← absName,
  ← repName, funFold, boolFold])

/-- Prove a conjunction of equations that hold by computation. -/
macro "clauses" : tactic => `(tactic| (
  try simp only [All]
  repeat' apply And.intro
  all_goals intros
  all_goals rfl))

end Hol2Lean.Candle.Faithful
