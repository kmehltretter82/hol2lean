import Tests.Functions

namespace Hol2Lean.Replay
set_option maxHeartbeats 0 in
run_cmd buildArticles (booleanArticles ++ functionArticles) (dataArticles.take 1) true

example : d1 Nat (fun m => d7 (m = 0) (d6 Nat (fun n => m = n.succ))) := p8e4161
example (α : Type u) [Nonempty α] :
    d1 α (fun e => d1 (α → Nat → α) (fun f => d8 (Nat → α) (fun g =>
      d3 (g 0 = e) (d1 Nat (fun n => g n.succ = f (g n) n))))) := p8e21543 α
end Hol2Lean.Replay
