import Hol2Lean.Candle.Synth.Model

namespace Hol2Lean.Candle.Synth
open Faithful Standard
export Lib (cond)

theorem type_induct {P : H_type → Prop} (var : ∀ n, P (.Tyvar n))
    (app : ∀ n l, (∀ a ∈ l, P a) → P (.Tyapp n l)) : ∀ a, P a :=
  H_type.rec (motive_1 := P) (motive_2 := fun l => ∀ a ∈ l, P a) var (fun n l => app n l) nofun
    fun _ _ h hs _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (hs _)

mutual
  def typeFold (f₀ : MLString → β) (f₁ : MLString → List H_type → List β → β) : H_type → β
    | .Tyvar n => f₀ n
    | .Tyapp n l => f₁ n l (typesFold f₀ f₁ l)
  def typesFold (f₀ : MLString → β) (f₁ : MLString → List H_type → List β → β) : List H_type → List β
    | [] => []
    | a :: l => typeFold f₀ f₁ a :: typesFold f₀ f₁ l
end

theorem typesFold_eq (f₀ : MLString → β) (f₁ : MLString → List H_type → List β → β) :
    ∀ l, typesFold f₀ f₁ l = l.map (typeFold f₀ f₁)
  | [] => rfl
  | a :: l => congrArg (typeFold f₀ f₁ a :: ·) (typesFold_eq f₀ f₁ l)

/- Only finitely many variables occur in a term. A string with sufficiently
   many primes therefore witnesses the exported VARIANT_PRIMES specification. -/
def leaves : H_term → List H_term
  | .Comb f x => leaves f ++ leaves x
  | .Abs _ t => leaves t
  | t => [t]

theorem free_mem {v : H_term} : ∀ t, h_VFREE_IN v t → v ∈ leaves t
  | .Var .., h | .Const .., h => List.mem_singleton.mpr h.symm
  | .Comb f x, h => List.mem_append.mpr (h.imp (free_mem f) (free_mem x))
  | .Abs _ t, h => free_mem t h.2

noncomputable def freeNames (t : H_term) := (leaves t).map fun v => (h_dest_var v).1.bytes

theorem freeName_mem {t x a} (h : h_VFREE_IN (.Var (.implode x) a) t) : x ∈ freeNames t :=
  List.mem_map.mpr ⟨_, free_mem t h, rfl⟩

private theorem length_primes : ∀ n, (genlist (const (39 : UInt8)) n).length = n
  | 0 => rfl
  | n+1 => by simp [genlist, snoc, length_primes n]

def fresh (t : H_term) (x : List UInt8) (a : H_type) (n : Nat) :=
  ¬h_VFREE_IN (.Var (.implode (x ++ genlist (const 39) n)) a) t

private theorem length_bound : ∀ l : List UInt8, l.length ≤ sizeOf l
  | [] => Nat.zero_le _
  | x :: l => by
    have := length_bound l
    simp only [List.length_cons, List.cons.sizeOf_spec]
    omega

theorem fresh_exists (t x a) : ∃ n, fresh t x a n := by
  refine ⟨sizeOf (freeNames t), fun h => ?_⟩
  have := List.sizeOf_lt_of_mem (freeName_mem h)
  have bound := Nat.lt_of_le_of_lt (length_bound _) this
  simp only [List.length_append, length_primes] at bound
  omega

theorem firstFresh (t x a) :
    fresh t x a (h_VARIANT_PRIMES t x a) ∧
    ∀ j < h_VARIANT_PRIMES t x a, h_VFREE_IN (.Var (.implode (x ++ genlist (const 39) j)) a) t := by
  obtain ⟨k, hk, h⟩ := (wf_def _).mp Nat.lt_wfRel.wf (fresh t x a) (fresh_exists t x a)
  exact Classical.epsilon_spec (p := fun n => fresh t x a n ∧
    ∀ j < n, h_VFREE_IN (.Var (.implode (x ++ genlist (const 39) j)) a) t)
    ⟨k, hk, fun j hj => Classical.byContradiction (h j hj)⟩

end Hol2Lean.Candle.Synth
