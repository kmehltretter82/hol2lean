import Hol2Lean.Candle.Semantics.Sets

/- The rest of setSpecScript.sml: uniqueness of the set operations, models
   with infinity and choice, and tuples. The soundness proof does not use
   them, but the comparison with HOL4 covers the whole theory. -/
namespace Hol2Lean.Candle.Semantics
open Lib

section
variable {U : Type u} (mem : U → U → Prop)

def isChoice (ch : U → U) := ∀ x, (∃ a, mem a x) → mem (ch x) x
def isInfinite (s : U) := ¬finite (fun a => mem a s)
def IsModel (m : (U → U → Prop) × U × (U → U)) :=
  IsSetTheory m.1 ∧ isInfinite m.1 m.2.1 ∧ isChoice m.1 m.2.2

variable {mem}

theorem separationUnique (e : extensional mem) {f g} (hf : isSeparation mem f) (hg : isSeparation mem g) : f = g :=
  funext fun x => funext fun P => (e _ _).mpr fun a => (hf x P a).trans (hg x P a).symm
theorem powerUnique (e : extensional mem) {f g} (hf : isPower mem f) (hg : isPower mem g) : f = g :=
  funext fun x => (e _ _).mpr fun a => (hf x a).trans (hg x a).symm
theorem unionUnique (e : extensional mem) {f g} (hf : isUnion mem f) (hg : isUnion mem g) : f = g :=
  funext fun x => (e _ _).mpr fun a => (hf x a).trans (hg x a).symm
theorem upairUnique (e : extensional mem) {f g} (hf : isUpair mem f) (hg : isUpair mem g) : f = g :=
  funext fun x => funext fun y => (e _ _).mpr fun a => (hf x y a).trans (hg x y a).symm
end

variable {U : Type u} [Nonempty U] (mem : U → U → Prop)

/-- The predicate represented by a set-theoretic function to the Booleans. -/
def holdsAt (s x : U) := apply mem s x = trueSet mem

noncomputable def tuple : List U → U
  | [] => emptySet mem
  | a::l => pairSet mem a (tuple l)

noncomputable def bigcross : List U → U
  | [] => one mem
  | a::l => product mem a (bigcross l)

variable {mem} (st : IsSetTheory mem)
include st

theorem pairNotEmpty {x y : U} : pairSet mem x y ≠ emptySet mem := fun h =>
  memEmpty st (h ▸ (memUpair st).mpr (.inl rfl) : mem (unit mem x) (emptySet mem))

theorem tupleEmpty : ∀ {l : List U}, tuple mem l = emptySet mem ↔ l = []
  | [] => ⟨fun _ => rfl,fun _ => rfl⟩
  | _::_ => ⟨fun h => absurd h (pairNotEmpty st),nofun⟩

theorem tupleInj : ∀ {l k : List U}, tuple mem l = tuple mem k ↔ l = k
  | [], k => ⟨fun h => ((tupleEmpty st).mp h.symm).symm,fun h => h ▸ rfl⟩
  | _::_, [] => ⟨fun h => absurd h (pairNotEmpty st),nofun⟩
  | _::_, _::_ => ⟨fun h => let p := pairInj st h; by rw [p.1, tupleInj.mp p.2],fun h => h ▸ rfl⟩

theorem upairInj {a b c d : U} : upair mem a b = upair mem c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    have m (z) : z = a ∨ z = b ↔ z = c ∨ z = d := by
      rw [← memUpair st, ← memUpair st]; exact iff_of_eq (congrArg (mem z) h)
    rcases (m a).mp (.inl rfl) with rfl | rfl
    · rcases (m b).mp (.inr rfl) with rfl | rfl
      · exact .inl ⟨rfl,((m d).mpr (.inr rfl)).elim Eq.symm Eq.symm⟩
      · exact .inl ⟨rfl,rfl⟩
    · rcases (m b).mp (.inr rfl) with rfl | rfl
      · exact .inr ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,((m c).mpr (.inl rfl)).elim Eq.symm Eq.symm⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact extend st fun z => (memUpair st).trans (or_comm.trans (memUpair st).symm)

theorem unitUpair {a b c : U} : unit mem a = upair mem b c ↔ a = b ∧ b = c := by
  refine (upairInj st).trans ⟨?_,fun ⟨h,k⟩ => .inl ⟨h,h.trans k⟩⟩
  rintro (⟨h,k⟩ | ⟨h,k⟩)
  · exact ⟨h,h.symm.trans k⟩
  · exact ⟨k,k.symm.trans h⟩

theorem memBinaryUnion {a x y : U} : mem a (binaryUnion mem x y) ↔ mem a x ∨ mem a y := by
  refine (memUnions st).trans ⟨fun ⟨b,h,k⟩ => ?_,fun h => ?_⟩
  · rcases (memUpair st).mp k with rfl | rfl
    · exact .inl h
    · exact .inr h
  · exact h.elim (fun h => ⟨x,h,(memUpair st).mpr (.inl rfl)⟩) fun h => ⟨y,h,(memUpair st).mpr (.inr rfl)⟩

/-- A set-theoretic choice function exists for every set of nonempty sets. -/
theorem choiceFunction {s : U} (h : ∀ a, mem a s → ∃ b, mem b a) :
    ∃ f, ∀ a, mem a s → mem (apply mem f a) a := by
  let pick (a : U) := Classical.epsilon fun b => mem b a
  have good {a} (ha : mem a s) : mem (pick a) a := Classical.epsilon_spec (h a ha)
  refine ⟨abstract mem s (unions mem s) pick,fun a ha => ?_⟩
  rw [applyAbstract st ha ((memUnions st).mpr ⟨a,good ha,ha⟩)]
  exact good ha

end Hol2Lean.Candle.Semantics
