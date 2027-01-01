import Init

/- CakeML's parallel move compiler, following the definitions in
   compiler/backend/reg_alloc/parmoveScript.sml. `none` is the temporary
   register. A move is a pair of destination and source. Both routes in
   experiments/parmove prove `Correct` over this file. -/
namespace Hol2Lean.Parmove

universe u v

/-- Moves to process, moves being processed, and moves already emitted. -/
abbrev State (α : Type u) :=
  List (Option α × Option α) × List (Option α × Option α) × List (Option α × Option α)

def windmill (moves : List (α × β)) : Prop := (moves.map Prod.fst).Nodup

def update [DecidableEq α] (a : α) (b : β) (f : α → β) : α → β :=
  fun c => if a = c then b else f c

/-- Perform all moves at once. -/
def parsem [DecidableEq α] (μ : List (α × α)) (ρ : α → β) : α → β :=
  ((μ.map Prod.fst).zip (μ.map (ρ ∘ Prod.snd))).foldl (fun f p => update p.1 p.2 f) ρ

/-- Perform the moves in order. -/
def seqsem [DecidableEq α] : List (α × α) → (α → β) → α → β
  | [], ρ => ρ
  | (d, s) :: τ, ρ => seqsem τ (update d (ρ s) ρ)

/-- Agreement on all registers other than the temporary. -/
def eqenv (ρ₁ ρ₂ : Option α → β) : Prop := ∀ r, r.isSome → ρ₁ r = ρ₂ r

def splitAtPki (p : Nat → α → Bool) (k : List α → List α → β) : List α → β
  | [] => k [] []
  | h :: t =>
    if p 0 h then k [] (h :: t)
    else splitAtPki (fun i => p (i + 1)) (fun l r => k (h :: l) r) t

/-- Continue a chain whose head move writes `d`. Either some waiting move
    reads `d` and must go first, or the head move is safe to emit. -/
def extend [DecidableEq α] (t : List (Option α × Option α)) (d s : Option α)
    (b l t₁ : List (Option α × Option α)) : List (Option α × Option α) → State α
  | rd :: t₂ => (t₁ ++ t₂, rd :: (d, s) :: b, l)
  | [] =>
    if h : b = [] then (t, [], (d, s) :: l)
    else
      let (d', s') := b.getLast h
      if s' = d then (t, b.dropLast ++ [(d', none)], (d, s) :: (none, d) :: l)
      else (t, b, (d, s) :: l)

def fstep [DecidableEq α] : State α → State α
  | ([], [], l) => ([], [], l)
  | ((d, s) :: t, [], l) => if s = d then (t, [], l) else (t, [(d, s)], l)
  | (t, (d, s) :: b, l) => splitAtPki (fun _ p => p.2 = d) (extend t d s b l) t

def size (st : State α) : Nat := 2 * st.1.length + st.2.1.length

theorem splitAtPki_cases (p : α → Bool) (k : List α → List α → β) (l : List α) :
    (∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ p x ∧ (∀ y ∈ l₁, ¬p y) ∧
      splitAtPki (fun _ => p) k l = k l₁ (x :: l₂)) ∨
    ((∀ y ∈ l, ¬p y) ∧ splitAtPki (fun _ => p) k l = k l []) := by
  induction l generalizing k with
  | nil => exact .inr ⟨by simp, rfl⟩
  | cons h t ih =>
    by_cases hp : p h
    · exact .inl ⟨[], h, t, by simp, hp, by simp, by simp [splitAtPki, hp]⟩
    · rcases ih (fun l r => k (h :: l) r) with ⟨l₁, x, l₂, rfl, hx, hl, e⟩ | ⟨hl, e⟩
      · exact .inl ⟨h :: l₁, x, l₂, rfl, hx, by simpa [hp] using hl, by simp [splitAtPki, hp, e]⟩
      · exact .inr ⟨by simpa [hp] using hl, by simp [splitAtPki, hp, e]⟩

theorem size_fstep [DecidableEq α] : ∀ st : State α, (∀ τ, st ≠ ([], [], τ)) →
    size (fstep st) < size st
  | ([], [], _), h => absurd rfl (h _)
  | ((d, s) :: t, [], l), _ => by
    simp only [fstep]; split <;> simp [size] <;> omega
  | (t, (d, s) :: b, l), _ => by
    simp only [fstep]
    rcases splitAtPki_cases (fun p : Option α × Option α => decide (p.2 = d)) (extend t d s b l) t with
      ⟨l₁, x, l₂, rfl, -, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · simp [size, extend]; omega
    · by_cases hb : b = []
      · simp [size, extend, hb]
      · have := List.length_pos_iff.mpr hb
        simp only [extend, hb, dite_false]
        split <;> simp [size] <;> omega

def pmov [DecidableEq α] : State α → State α
  | ([], [], l) => ([], [], l)
  | (m :: t, b, l) => pmov (fstep (m :: t, b, l))
  | ([], m :: b, l) => pmov (fstep ([], m :: b, l))
termination_by st => size st
decreasing_by all_goals exact size_fstep _ nofun

/-- Order the moves, using the temporary register to break cycles. -/
def parmove [DecidableEq α] (xs : List (α × α)) : List (Option α × Option α) :=
  (pmov (xs.map fun (x, y) => (some x, some y), [], [])).2.2.reverse

/-- HOL4's parmove_correct. -/
def Correct : Prop :=
  ∀ {α : Type u} {β : Type v} [DecidableEq α] (xs : List (α × α)), windmill xs →
    ∀ ρ : Option α → β,
      eqenv (seqsem (parmove xs) ρ) (parsem (xs.map fun (x, y) => (some x, some y)) ρ)

-- A swap needs the temporary. A chain does not.
example : parmove [(1, 2), (2, 1)] = [(none, some 2), (some 2, some 1), (some 1, none)] := by
  simp [parmove, pmov, fstep, extend, splitAtPki]
example : parmove [(1, 2), (2, 3), (3, 3)] = [(some 1, some 2), (some 2, some 3)] := by
  simp [parmove, pmov, fstep, extend, splitAtPki]

end Hol2Lean.Parmove
