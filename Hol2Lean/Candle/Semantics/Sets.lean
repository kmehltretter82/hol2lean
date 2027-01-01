import Hol2Lean.Lib

/- The set theory in which Candle interprets HOL, after setSpecScript.sml.
   Membership is an arbitrary relation on an arbitrary type. Everything that
   depends on its laws takes IsSetTheory as an explicit premise. -/
namespace Hol2Lean.Candle.Semantics
open Lib

variable {U : Type u} [Nonempty U] (mem : U → U → Prop)

def extensional := ∀ x y, x = y ↔ ∀ a, mem a x ↔ mem a y
def isSeparation (sub : U → (U → Prop) → U) := ∀ x P a, mem a (sub x P) ↔ mem a x ∧ P a
def isPower (power : U → U) := ∀ x a, mem a (power x) ↔ ∀ b, mem b a → mem b x
def isUnion (union : U → U) := ∀ x a, mem a (union x) ↔ ∃ b, mem a b ∧ mem b x
def isUpair (upair : U → U → U) := ∀ x y a, mem a (upair x y) ↔ a = x ∨ a = y

def IsSetTheory := extensional mem ∧ (∃ f, isSeparation mem f) ∧ (∃ f, isPower mem f) ∧
  (∃ f, isUnion mem f) ∧ ∃ f, isUpair mem f

noncomputable def separate := Classical.epsilon (isSeparation mem)
noncomputable def power := Classical.epsilon (isPower mem)
noncomputable def unions := Classical.epsilon (isUnion mem)
noncomputable def upair := Classical.epsilon (isUpair mem)

noncomputable def emptySet : U := separate mem arb (Lib.const False)
noncomputable def unit (x : U) := upair mem x x
noncomputable def one : U := unit mem (emptySet mem)
noncomputable def two : U := upair mem (emptySet mem) (one mem)
noncomputable def pairSet (x y : U) := upair mem (unit mem x) (upair mem x y)
noncomputable def binaryUnion (x y : U) := unions mem (upair mem x y)
noncomputable def product (x y : U) := separate mem (power mem (power mem (binaryUnion mem x y)))
  fun a => ∃ b c, mem b x ∧ mem c y ∧ a = pairSet mem b c
noncomputable def relspace (x y : U) := power mem (product mem x y)
noncomputable def funspace (x y : U) := separate mem (relspace mem x y)
  fun f => ∀ a, mem a x → ∃ b, mem (pairSet mem a b) f ∧ ∀ c, mem (pairSet mem a c) f → c = b
noncomputable def apply (f x : U) := Classical.epsilon fun a => mem (pairSet mem x a) f
noncomputable def trueSet : U := emptySet mem
noncomputable def falseSet : U := one mem
noncomputable def boolean (b : Prop) : U := cond b (trueSet mem) (falseSet mem)
noncomputable def abstract (dom rng : U) (f : U → U) := separate mem (product mem dom rng)
  fun x => ∃ a, x = pairSet mem a (f a)

variable {mem} (st : IsSetTheory mem)
include st

omit [Nonempty U] in
theorem extend {x y : U} (h : ∀ a, mem a x ↔ mem a y) : x = y := (st.1 x y).mpr h

theorem memSep {x P a} : mem a (separate mem x P) ↔ mem a x ∧ P a := Classical.epsilon_spec st.2.1 x P a
theorem memPower {x a} : mem a (power mem x) ↔ ∀ b, mem b a → mem b x :=
  Classical.epsilon_spec st.2.2.1 x a
theorem memUnions {x a} : mem a (unions mem x) ↔ ∃ b, mem a b ∧ mem b x :=
  Classical.epsilon_spec st.2.2.2.1 x a
theorem memUpair {x y a} : mem a (upair mem x y) ↔ a = x ∨ a = y :=
  Classical.epsilon_spec st.2.2.2.2 x y a

theorem memEmpty {a} : ¬mem a (emptySet mem) := fun h => ((memSep st).mp h).2
theorem memUnit {x a} : mem a (unit mem x) ↔ a = x := (memUpair st).trans (or_self_iff)
theorem memOne {a} : mem a (one mem) ↔ a = emptySet mem := memUnit st

theorem unitInj {x y : U} (h : unit mem x = unit mem y) : x = y :=
  (memUnit st).mp (h ▸ (memUnit st).mpr rfl)

theorem pairInj {a b c d : U} (h : pairSet mem a b = pairSet mem c d) : a = c ∧ b = d := by
  have m (z) : z = unit mem a ∨ z = upair mem a b ↔ z = unit mem c ∨ z = upair mem c d := by
    rw [← memUpair st, ← memUpair st]; exact iff_of_eq (congrArg (mem z) h)
  have ac : a = c := by
    rcases (m _).mp (.inl rfl) with e | e
    · exact unitInj st e
    · exact ((memUnit st).mp (e ▸ (memUpair st).mpr (.inl rfl) : mem c (unit mem a))).symm
  subst ac
  refine ⟨rfl,?_⟩
  have right {u v : U} (k : upair mem a u = unit mem a ∨ upair mem a u = upair mem a v) : u = a ∨ u = v := by
    have i : mem u (upair mem a u) := (memUpair st).mpr (.inr rfl)
    rcases k with k | k
    · exact .inl ((memUnit st).mp (k ▸ i))
    · exact (memUpair st).mp (k ▸ i)
  rcases right ((m _).mp (.inr rfl)) with e | e
  · rcases right ((m _).mpr (.inr rfl)) with k | k
    · exact e.trans k.symm
    · exact k.symm
  · exact e

theorem memProduct {a x y} : mem a (product mem x y) ↔ ∃ b c, mem b x ∧ mem c y ∧ a = pairSet mem b c := by
  refine (memSep st).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨b,c,hb,hc,rfl⟩ := h
  have both (z) : mem z x ∨ mem z y → mem z (binaryUnion mem x y) := fun k => (memUnions st).mpr
    (k.elim (fun k => ⟨x,k,(memUpair st).mpr (.inl rfl)⟩) fun k => ⟨y,k,(memUpair st).mpr (.inr rfl)⟩)
  refine (memPower st).mpr fun u hu => (memPower st).mpr fun v hv => both v ?_
  rcases (memUpair st).mp hu with rfl | rfl
  · exact .inl ((memUnit st).mp hv ▸ hb)
  · exact ((memUpair st).mp hv).elim (fun e => .inl (e ▸ hb)) fun e => .inr (e ▸ hc)

theorem memAbstract {x s t f} : mem x (abstract mem s t f) ↔
    ∃ a, mem a s ∧ mem (f a) t ∧ x = pairSet mem a (f a) := by
  refine (memSep st).trans ⟨fun ⟨h,a,e⟩ => ?_,fun ⟨a,ha,hf,e⟩ => ⟨(memProduct st).mpr ⟨a,f a,ha,hf,e⟩,a,e⟩⟩
  obtain ⟨b,c,hb,hc,k⟩ := (memProduct st).mp h
  obtain ⟨rfl,rfl⟩ := pairInj st (e.symm.trans k)
  exact ⟨a,hb,hc,e⟩

theorem pairAbstract {a b s t f} : mem (pairSet mem a b) (abstract mem s t f) ↔
    mem a s ∧ mem (f a) t ∧ b = f a := by
  refine (memAbstract st).trans ⟨fun ⟨c,hc,hf,e⟩ => ?_,fun ⟨ha,hf,e⟩ => ⟨a,ha,hf,e ▸ rfl⟩⟩
  obtain ⟨rfl,rfl⟩ := pairInj st e
  exact ⟨hc,hf,rfl⟩

theorem applyAbstract {f x s t} (hx : mem x s) (hf : mem (f x) t) : apply mem (abstract mem s t f) x = f x :=
  have h : ∃ b, mem (pairSet mem x b) (abstract mem s t f) := ⟨f x,(pairAbstract st).mpr ⟨hx,hf,rfl⟩⟩
  ((pairAbstract st).mp (Classical.epsilon_spec h)).2.2

theorem memFunspace {f s t} : mem f (funspace mem s t) ↔ (∀ p, mem p f → mem p (product mem s t)) ∧
    ∀ a, mem a s → ∃ b, mem (pairSet mem a b) f ∧ ∀ c, mem (pairSet mem a c) f → c = b :=
  (memSep st).trans (and_congr_left' (memPower st))

theorem applySpec {f s t x} (hf : mem f (funspace mem s t)) (hx : mem x s) :
    mem (pairSet mem x (apply mem f x)) f ∧ mem (apply mem f x) t := by
  have h := (memFunspace st).mp hf
  obtain ⟨b,hb,_⟩ := h.2 x hx
  have k : mem (pairSet mem x (apply mem f x)) f := Classical.epsilon_spec (p := fun a => mem (pairSet mem x a) f) ⟨b,hb⟩
  obtain ⟨c,d,_,hd,e⟩ := (memProduct st).mp (h.1 _ k)
  exact ⟨k,(pairInj st e).2 ▸ hd⟩

theorem applyMem {f x s t} (hx : mem x s) (hf : mem f (funspace mem s t)) : mem (apply mem f x) t :=
  (applySpec st hf hx).2

theorem abstractMem {f s t} (h : ∀ x, mem x s → mem (f x) t) : mem (abstract mem s t f) (funspace mem s t) :=
  (memFunspace st).mpr ⟨fun _ m => ((memSep st).mp m).1,fun a ha =>
    ⟨f a,(pairAbstract st).mpr ⟨ha,h a ha,rfl⟩,fun _ m => ((pairAbstract st).mp m).2.2⟩⟩

theorem abstractEq {s t₁ t₂ f g} (h : ∀ x, mem x s → mem (f x) t₁ ∧ mem (g x) t₂ ∧ f x = g x) :
    abstract mem s t₁ f = abstract mem s t₂ g := by
  refine extend st fun p => (memAbstract st).trans (Iff.trans ?_ (memAbstract st).symm)
  exact ⟨fun ⟨a,ha,_,e⟩ => ⟨a,ha,(h a ha).2.1,(h a ha).2.2 ▸ e⟩,
    fun ⟨a,ha,_,e⟩ => ⟨a,ha,(h a ha).1,(h a ha).2.2.symm ▸ e⟩⟩

/-- Every function is the abstraction of its own application. -/
theorem funspaceEta {z s t} (hz : mem z (funspace mem s t)) : z = abstract mem s t (apply mem z) := by
  have h := (memFunspace st).mp hz
  refine extend st fun p => Iff.trans ⟨fun m => ?_,fun ⟨a,ha,_,e⟩ => ?_⟩ (memAbstract st).symm
  · obtain ⟨a,b,ha,hb,rfl⟩ := (memProduct st).mp (h.1 p m)
    obtain ⟨c,_,only⟩ := h.2 a ha
    have same : b = apply mem z a := (only b m).trans (only _ (applySpec st hz ha).1).symm
    exact ⟨a,ha,same ▸ hb,same ▸ rfl⟩
  · exact e ▸ (applySpec st hz ha).1

theorem funspaceExt {f g s t} (hf : mem f (funspace mem s t)) (hg : mem g (funspace mem s t))
    (h : ∀ x, mem x s → apply mem f x = apply mem g x) : f = g := by
  rw [funspaceEta st hf, funspaceEta st hg]
  exact abstractEq st fun x hx => ⟨applyMem st hx hf,applyMem st hx hg,h x hx⟩

/- Truth values. -/

theorem trueNeFalse : trueSet mem ≠ falseSet mem := fun h =>
  memEmpty st (h ▸ (memOne st).mpr rfl : mem (emptySet mem) (trueSet mem))

theorem memBoolset {x} : mem x (two mem) ↔ x = trueSet mem ∨ x = falseSet mem := memUpair st

theorem booleanMem (b) : mem (boolean mem b) (two mem) := by
  by_cases h : b
  · exact (memBoolset st).mpr (.inl (ite_eq_left h))
  · exact (memBoolset st).mpr (.inr (ite_eq_right h))

theorem booleanTrue {b} : boolean mem b = trueSet mem ↔ b := by
  by_cases h : b
  · exact ⟨fun _ => h,fun _ => ite_eq_left h⟩
  · exact ⟨fun e => absurd (e.symm.trans (ite_eq_right h)) (trueNeFalse st),fun k => absurd k h⟩

theorem funspaceInhabited {s t : U} (h : ∃ x, mem x t) : ∃ f, mem f (funspace mem s t) :=
  h.elim fun x hx => ⟨abstract mem s t fun _ => x,abstractMem st fun _ _ => hx⟩

end Hol2Lean.Candle.Semantics
