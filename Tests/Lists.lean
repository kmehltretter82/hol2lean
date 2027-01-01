import Tests.Numbers

namespace Hol2Lean.Replay
set_option maxHeartbeats 0 in
run_cmd do
  buildArticles (booleanArticles ++ functionArticles ++ dataArticles.take 1)
    ((dataArticles.drop 1).take 1) true

theorem append_agrees (α : Type u) [Nonempty α] (xs ys : List α) : d18 α xs ys = xs ++ ys :=
  List.rec (motive := fun l => d18 α l ys = l ++ ys)
    (Imports.specializeAll (p9e3870 α) ys)
    (fun h t ih =>
      (Imports.specializeAll (Imports.specializeAll
        (Imports.specializeAll (p9e3894 α) ys) h) t).trans (congrArg (List.cons h) ih)) xs
end Hol2Lean.Replay
