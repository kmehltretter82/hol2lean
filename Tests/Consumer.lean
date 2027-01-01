import Hol2Lean

open Hol2Lean

theorem consumer {α : Type u} [Nonempty α] (xs ys zs : List α) :
    ((xs ++ ys) ++ (zs ++ [])).reverse = (zs.reverse ++ ys.reverse) ++ xs.reverse := by
  rw [APPEND_NIL α zs, REVERSE_APPEND α (xs ++ ys) zs,
      REVERSE_APPEND α xs ys, APPEND_ASSOC α zs.reverse ys.reverse xs.reverse]
