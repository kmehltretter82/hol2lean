import Hol2Lean.CakeML.Expressions

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

/-- Resolve names with decidable equality on byte strings. -/
def search (x : MLString) : List (MLString × A) → Option A
  | [] => none
  | (n,v)::xs => if n = x then some v else search x xs

def resolve : Names A → Name → Option A
  | .bind xs _, .short x => search x xs
  | .bind _ ms, .long m i => (search m ms).bind fun s => resolve s i

theorem searchEq (x : MLString) (xs : List (MLString × A)) : search x xs = Lib.lookup xs x := by
  induction xs <;> simp_all [search,Lib.lookup]

theorem resolveEq (e : Names A) (i : Name) : resolve e i = nsLookup e i := by
  induction i generalizing e <;> cases e <;> simp [resolve,nsLookup,searchEq]
  case long.bind m i ih _ ms => cases Lib.lookup ms m <;> first | rfl | exact ih _

def writeRef (k : Nat) (v : V) (s : Memory V) :=
  match CakeML.lookup k s with
  | some (.ref _) => some (s.set k (.ref v))
  | _ => none

theorem writeRefEq (k : Nat) (v : V) (s : Memory V) :
    writeRef k v s = assign k (.ref v) s := by
  unfold writeRef assign
  cases CakeML.lookup k s <;> first | rfl | cases ‹Cell V› <;> simp [sameKind]

end Hol2Lean.CakeML.Ref
