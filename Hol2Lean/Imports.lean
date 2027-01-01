import Init

/- Interpret the closed assumptions in the reference checker's numbering. -/
namespace Hol2Lean

def All {α : Type u} (p : α → Prop) : Prop := ∀ x, p x
def Imp (p q : Prop) : Prop := p → q

namespace Imports

theorem i1 : True := True.intro

theorem i2 (α : Type u) [h : Nonempty α] : ∀ t : Prop, (∀ _ : α, t) = t :=
  fun _ => propext ⟨fun f => h.elim f, fun p _ => p⟩

private def truth : Prop := (fun p : Prop => p) = (fun p => p)

theorem eta (α : Type u) [Nonempty α] (β : Type v) [Nonempty β] :
    (fun f : α → β => (fun x => f x) = f) = fun _ => truth :=
  funext fun _ => propext ⟨fun _ => rfl, fun _ => rfl⟩

private def both (p q : Prop) : Prop :=
  (fun f : Prop → Prop → Prop => f p q) = fun f => f truth truth

private theorem implication (p q : Prop) (h : p → q) : both p q = p :=
  propext ⟨fun e => Eq.mpr (congrFun e (fun x _ => x)) rfl,
    fun hp => funext fun f =>
      congr (congrArg f (propext ⟨fun _ => rfl, fun _ => hp⟩))
        (propext ⟨fun _ => rfl, fun _ => h hp⟩)⟩

theorem selection (α : Type u) [Nonempty α] :
    (fun r : α → Prop =>
      (fun x => both (r x) (r (Classical.epsilon r)) = r x) = fun _ => truth) =
    fun _ => truth :=
  funext fun r => propext ⟨fun _ => rfl, fun _ =>
    funext fun x => propext ⟨fun _ => rfl, fun _ =>
      implication _ _ fun hx => Classical.epsilon_spec (show ∃ y, r y from ⟨x,hx⟩)⟩⟩

theorem i4 (α : Type u) [Nonempty α] :
    @All α = (fun p => p = fun _ => True) :=
  funext fun _ => propext
    ⟨fun h => funext fun x => eq_true (h x),
     fun e x => Eq.mpr (congrFun e x) True.intro⟩

theorem i5 (α : Type u) [Nonempty α] : ∀ x : α, (x = x) = True :=
  fun _ => eq_true rfl

theorem i6 : Imp = fun p q => (p ∧ q) = p :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => propext ⟨And.left, fun hp => ⟨hp, h hp⟩⟩,
     fun e hp => (Eq.mpr e hp).right⟩

theorem i7 : And = fun p q =>
    (fun f : Prop → Prop → Prop => f p q) = (fun f => f True True) :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => funext fun f => congr (congrArg f (eq_true h.left)) (eq_true h.right),
     fun e => Eq.mpr (congrFun e And) ⟨True.intro, True.intro⟩⟩

theorem i8 (α : Type u) [Nonempty α] :
    ∀ p : List α → Prop, (p [] ∧ ∀ t, p t → ∀ h, p (h :: t)) → ∀ l, p l :=
  fun p h => List.rec (motive := p) h.left (fun a t ih => h.right t ih a)

theorem i10 (α : Type u) [Nonempty α] :
    (∀ l : List α, [] ++ l = l) ∧
    (∀ l₁ l₂ : List α, ∀ h, (h :: l₁) ++ l₂ = h :: (l₁ ++ l₂)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

section
variable {α : Type u}
  (nilLaw : ∀ xs : List α, xs ++ [] = xs)
  (assoc : ∀ xs ys zs : List α, xs ++ (ys ++ zs) = (xs ++ ys) ++ zs)

/- First construct a prefix uniformly in the accumulator. -/
include assoc in
theorem accumulator (xs : List α) :
    ∃ r : List α, ∀ ys, xs.reverseAux ys = r ++ ys :=
  List.rec (motive := fun l => ∃ r : List α, ∀ ys, l.reverseAux ys = r ++ ys)
    ⟨[], fun _ => rfl⟩
    (fun x _ ih => ih.elim fun r hr =>
      ⟨r ++ [x], fun ys => (hr (x :: ys)).trans (assoc r [x] ys)⟩) xs

/- Identify that prefix by running the accumulator on the empty list. -/
include nilLaw assoc in
theorem i9 : (([] : List α).reverse = []) ∧
    (∀ (h : α) (t : List α), (h :: t).reverse = t.reverse ++ [h]) :=
  ⟨rfl, fun h t => (accumulator assoc t).elim fun r hr =>
    (hr [h]).trans (congrArg (fun l => l ++ [h]) ((hr []).trans (nilLaw r)).symm)⟩

end
end Imports
end Hol2Lean
