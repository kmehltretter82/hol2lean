import Tests.Lists

namespace Hol2Lean.Replay
set_option maxHeartbeats 0 in
run_cmd do
  buildArticles (booleanArticles ++ functionArticles ++ dataArticles.take 2)
    (dataArticles.drop 2) true

theorem add_agrees (m n : Nat) : d20 m n = m + n :=
  Nat.rec (motive := fun i => d20 i n = i + n)
    ((Imports.specializeAll p10e3533 n).trans (Nat.zero_add n).symm)
    (fun k ih => (Imports.specializeAll (Imports.specializeAll p10e3521 k) n).trans
      ((congrArg Nat.succ ih).trans (Nat.succ_add k n).symm)) m
end Hol2Lean.Replay
