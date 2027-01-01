import Hol2Lean.Candle.Monadic.Proof.Context

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_type_lt h_term_lt h_TYPE_CMP h_TERM_CMP)

/- Reflect both order relations, including the list recursion on type
   arguments. The kernel's comparison functions also shortcut equal inputs. -/
private theorem ltList : ∀ (l r : List H_type),
    (∀ x ∈ l, ∀ y, h_type_lt x y ↔ typeLt (readType x) (readType y)) →
    (llex h_type_lt l r ↔ llex typeLt (l.map readType) (r.map readType))
  | [], [], _ | [], _::_, _ | _::_, [], _ => by simp [llex]
  | x::xs, y::ys, ih => by
    simp only [List.map_cons, llex, ih x List.mem_cons_self, typeInj,
      ltList xs ys (fun a m => ih a (.tail _ m))]

private theorem ltType (a b) : h_type_lt a b ↔ typeLt (readType a) (readType b) := by
  induction a using Synth.type_induct generalizing b with
  | var n =>
    cases b <;> rw [Synth.Syntax.type_lt_cases] <;> simp [typeLt, compareType, compareName_lt]
  | app n l ih =>
    cases b with
    | Tyvar => rw [Synth.Syntax.type_lt_cases]; simp [typeLt, compareType]
    | Tyapp k r =>
      rw [Synth.Syntax.type_lt_cases, readApp, readApp, typeLt_app]
      simp [lex, ltList l r ih, and_assoc, and_left_comm]

private theorem ltTerm (x y) : h_term_lt x y ↔ termLt (readTerm x) (readTerm y) := by
  induction x generalizing y <;> cases y <;>
    rw [Synth.Syntax.term_lt_cases, termLt_cases] <;>
    simp_all [readTerm, termStep, lex, readInj, ltType, and_assoc, and_left_comm, and_comm]

private theorem cmpName (x y) : nameCompare x y = compareName x y := by
  unfold nameCompare nameLe
  rw [← compareName_lt, ← compareName_eq]
  cases compareName x y <;> simp [cond]

private theorem orderNext (a b) : orderCase a .lt b .gt = next a b := by cases a <;> rfl

private theorem typeRead (x y) : h_TYPE_CMP x y = compareType (readType x) (readType y) := by
  unfold h_TYPE_CMP toOrdering
  rw [ltType, ← typeInj, ← compareType_eq, typeLt]
  cases compareType (readType x) (readType y) <;> simp

private theorem termRead (x y) : h_TERM_CMP x y = compareTerm (readTerm x) (readTerm y) := by
  unfold h_TERM_CMP toOrdering
  rw [ltTerm, ← readInj, ← compareTerm_eq, termLt]
  cases compareTerm (readTerm x) (readTerm y) <;> simp

theorem typeSelf (x) : h_TYPE_CMP x x = .eq :=
  (typeRead x x).trans ((compareType_eq _ _).mpr rfl)

theorem termSelf (x) : h_TERM_CMP x x = .eq :=
  (termRead x x).trans ((compareTerm_eq _ _).mpr rfl)

private theorem listRead : ∀ l r,
    listCompare h_TYPE_CMP l r = compareTypes (l.map readType) (r.map readType)
  | [], [] | [], _::_ | _::_, [] => by simp [listCompare, compareTypes]
  | a::l, b::r => by rw [listCompare, typeRead, orderNext, listRead l r]; simp [compareTypes]

mutual
  theorem cmpType (x y) : h_type_cmp x y = h_TYPE_CMP x y := by
    by_cases h : x = y
    · subst y; rw [Monadic.Facts.type_cmp_def.1]; simp [cond, typeSelf]
    rw [Monadic.Facts.type_cmp_def.1, typeRead]
    simp only [cond, h, ↓reduceIte]
    cases x <;> cases y <;> simp [pairCase, Synth.h_type_CASE, cmpName, compareType]
    case Tyapp.Tyapp _ a _ b => rw [cmpList a b, orderNext, listRead]
  termination_by Synth.h_type_size x
  decreasing_by simp only [Synth.h_type_size, Synth.add_eq, id, bit1]; omega

  theorem cmpList (l r) : h_type_list_cmp l r = listCompare h_TYPE_CMP l r := by
    by_cases h : l = r
    · subst r; rw [Monadic.Facts.type_cmp_def.2, listRead]
      simp [cond]
      exact ((compareTypes_eq _ _).mpr rfl).symm
    rw [Monadic.Facts.type_cmp_def.2]
    simp only [cond, h, ↓reduceIte]
    cases l <;> cases r <;> simp [listCompare, pairCase, listCase]
    case cons.cons x xs y ys => rw [cmpType x y, cmpList xs ys]
  termination_by listSize Synth.h_type_size l
  decreasing_by all_goals simp only [listSize] <;> omega
end

private theorem shortcut (x y z) (step : z = h_TERM_CMP x y) :
    cond (x = y) Ordering.eq z = h_TERM_CMP x y := by
  by_cases h : x = y <;> simp [h, cond, termSelf, step]

theorem cmpTerm (x y) : h_term_cmp x y = h_TERM_CMP x y := by
  induction x generalizing y <;> rw [Monadic.Facts.term_cmp_def] <;> apply shortcut <;>
    cases y <;> simp_all [pairCase, Synth.h_term_CASE, cmpName, termRead, cmpType, typeRead,
      orderNext, readTerm, compareTerm]

end Hol2Lean.Candle.Monadic.Proof
