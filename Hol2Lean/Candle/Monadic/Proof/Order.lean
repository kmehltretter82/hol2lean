import Hol2Lean.Candle.Monadic.Proof.Alpha

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_ORDAV h_ORDA h_TYPE_CMP h_TERM_CMP)

/-- Possible comparisons of x with y, y with z, and x with z. Equal
    comparisons can represent distinct terms with renamed binders. -/
inductive Triangle : Ordering → Ordering → Ordering → Prop where
  | ll : Triangle .lt .lt .lt
  | le : Triangle .lt .eq .lt
  | lg {c} : Triangle .lt .gt c
  | el : Triangle .eq .lt .lt
  | ee : Triangle .eq .eq .eq
  | eg : Triangle .eq .gt .gt
  | gl {c} : Triangle .gt .lt c
  | ge : Triangle .gt .eq .gt
  | gg : Triangle .gt .gt .gt

namespace Triangle

theorem onLeft (c) : Triangle c .lt .lt := by cases c <;> constructor
theorem onRight (c) : Triangle .lt c .lt := by cases c <;> constructor
theorem revLeft (c) : Triangle c .gt .gt := by cases c <;> constructor
theorem revRight (c) : Triangle .gt c .gt := by cases c <;> constructor

theorem lexicographic {a b c d e f} (h : Triangle a b c) (k : Triangle d e f) :
    Triangle (next a d) (next b e) (next c f) := by
  cases h <;> first | exact k | exact onLeft _ | exact revLeft _ | exact onRight _ |
    exact revRight _ | constructor

theorem nat (x y z : Nat) : Triangle (compare x y) (compare y z) (compare x z) := by
  cases h : compare x y <;> cases k : compare y z <;> cases t : compare x z <;>
    first | constructor | (simp only [Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_gt] at *; omega)

private theorem thenEq (a b : Ordering) : a.then b = next a b := by cases a <;> rfl

private theorem names : ∀ x y z : List Nat, Triangle (compare x y) (compare y z) (compare x z)
  | [], [], [] => .ee
  | [], [], _::_ => .el
  | [], _::_, [] => .lg
  | _::_, [], [] => .ge
  | _::_, [], _::_ => .gl
  | [], _::_, _::_ => onRight _
  | _::_, _::_, [] => revLeft _
  | a::l, b::r, c::s => by
    simp only [List.compare_cons_cons, thenEq]
    exact (nat a b c).lexicographic (names l r s)

theorem name (x y z) : Triangle (compareName x y) (compareName y z) (compareName x z) :=
  names _ _ _

mutual
  theorem ty : ∀ x y z : HolType, Triangle (compareType x y) (compareType y z) (compareType x z)
    | .tyvar a, .tyvar b, .tyvar c => by simp only [compareType]; exact name a b c
    | .tyapp a l, .tyapp b r, .tyapp c s => by
      simp only [compareType]; exact (name a b c).lexicographic (args l r s)
    | .tyvar _, .tyapp .., .tyvar _ => by simp only [compareType]; exact .lg
    | .tyapp .., .tyvar _, .tyapp .. => by simp only [compareType]; exact .gl
    | .tyvar _, .tyvar _, .tyapp .. => by simp only [compareType]; exact onLeft _
    | .tyvar _, .tyapp .., .tyapp .. => by simp only [compareType]; exact onRight _
    | .tyapp .., .tyapp .., .tyvar _ => by simp only [compareType]; exact revLeft _
    | .tyapp .., .tyvar _, .tyvar _ => by simp only [compareType]; exact revRight _

  theorem args : ∀ x y z, Triangle (compareTypes x y) (compareTypes y z) (compareTypes x z)
    | [], [], [] => by simp only [compareTypes]; exact .ee
    | [], [], _::_ => by simp only [compareTypes]; exact .el
    | [], _::_, [] => by simp only [compareTypes]; exact .lg
    | _::_, [], [] => by simp only [compareTypes]; exact .ge
    | _::_, [], _::_ => by simp only [compareTypes]; exact .gl
    | [], _::_, _::_ => by simp only [compareTypes]; exact onRight _
    | _::_, _::_, [] => by simp only [compareTypes]; exact revLeft _
    | a::l, b::r, c::s => by simp only [compareTypes]; exact (ty a b c).lexicographic (args l r s)
end

end Triangle

/-- The three comparisons descend through the same binders in three terms. -/
inductive Binders : Env → Env → Env → Prop where
  | nil : Binders [] [] []
  | cons {e f g x y z} : Binders e f g →
      Binders ((x,y)::e) ((y,z)::f) ((x,z)::g)

namespace Triangle

private theorem variables (s t u) (base : Triangle (h_TERM_CMP s t) (h_TERM_CMP t u)
    (h_TERM_CMP s u)) : ∀ {e f g}, Binders e f g →
    Triangle (h_ORDAV e s t) (h_ORDAV f t u) (h_ORDAV g s u)
  | _,_,_,.nil => by simp only [h_ORDAV]; exact base
  | _,_,_,.cons (x := x) (y := y) (z := z) tail => by
    by_cases a : s = x <;> by_cases b : t = y <;> by_cases c : u = z <;>
      simp only [h_ORDAV, cond, a, b, c, ↓reduceIte] <;> first
      | exact variables s t u base tail
      | exact onLeft _
      | exact onRight _
      | exact revLeft _
      | exact revRight _
      | constructor

theorem order (s t u) {e f g} (h : Binders e f g) :
    Triangle (h_ORDA e s t) (h_ORDA f t u) (h_ORDA g s u) := by
  induction s generalizing t u e f g <;> cases t <;> cases u <;>
    simp only [h_ORDA, letIn, ← next_cond] <;> first
    | exact onLeft _
    | exact onRight _
    | exact revLeft _
    | exact revRight _
    | exact .lg
    | exact .gl
    | skip
  case Var.Var.Var =>
    apply variables _ _ _ _ h
    simp only [termRead, readTerm, compareTerm]
    exact (name _ _ _).lexicographic (ty _ _ _)
  case Const.Const.Const =>
    simp only [termRead, readTerm, compareTerm]
    exact (name _ _ _).lexicographic (ty _ _ _)
  case Comb.Comb.Comb _ _ hf hx _ _ _ _ =>
    exact (hf _ _ h).lexicographic (hx _ _ h)
  case Abs.Abs.Abs _ _ _ ih _ _ _ _ =>
    simp only [typeRead]
    exact (ty _ _ _).lexicographic (ih _ _ (.cons h))

end Triangle

noncomputable abbrev cmp := h_ORDA []

theorem triangle (x y z) : Triangle (cmp x y) (cmp y z) (cmp x z) :=
  Triangle.order x y z .nil

theorem cmpSelf (x) : cmp x x = .eq := ordaSelf x emptyDiag

theorem cmpSwap (x y) : cmp x y = (cmp y x).swap :=
  let step : ∀ {a b}, Triangle a b .eq → a = b.swap := fun h => by cases h <;> rfl
  step (cmpSelf x ▸ triangle x y x)

theorem cmpTrans {x y z} (xy : cmp x y = .lt) (yz : cmp y z = .lt) : cmp x z = .lt :=
  let step : ∀ {a}, Triangle .lt .lt a → a = .lt := fun h => by cases h; rfl
  step (by simpa only [xy,yz] using triangle x y z)

theorem cmpSame {x y} (eq : cmp x y = .eq) (z) : cmp x z = cmp y z :=
  let step : ∀ {a b}, Triangle .eq a b → b = a := fun h => by cases h <;> rfl
  step (eq ▸ triangle x y z)

private theorem varEq : ∀ e x a y b,
    h_ORDAV e (.Var x a) (.Var y b) = .eq ↔ alphaPair e (.Var x a,.Var y b)
  | [], x, a, y, b => by simp [h_ORDAV, termRead, compareTerm_eq, readInj, alphaPair]
  | (s,t)::e, x, a, y, b => by
    by_cases l : H_term.Var x a = s <;> by_cases r : H_term.Var y b = t <;>
      simp [h_ORDAV, alphaPair, cond, l, r, Ne.symm, varEq e x a y b]

theorem compareAlpha (x y e) : h_ORDA e x y = .eq ↔ Synth.h_RACONV e (x,y) := by
  induction x generalizing y e <;> cases y <;> rw [Synth.Syntax.RACONV_cases] <;>
    simp only [h_ORDA, letIn, ← next_cond, next_eq] <;>
    simp_all [varEq, typeRead, termRead,
      compareType_eq, compareTerm_eq, typeInj, readInj, and_assoc, and_left_comm, and_comm]
  case Const.Const => simp only [eq_comm]

theorem cmpEq (x y) : cmp x y = .eq ↔ Synth.h_ACONV x y := compareAlpha x y []

end Hol2Lean.Candle.Monadic.Proof
