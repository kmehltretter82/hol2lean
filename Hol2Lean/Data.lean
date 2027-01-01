import Hol2Lean.Standard

namespace Hol2Lean
open Replay

/- Use the actual Boolean functions from bool-def for the four data imports.
   The natural number and list types are interpreted by Lean's inductives. -/
namespace Imports

theorem introduceAll {α : Type u} [Nonempty α] {p : α → Prop}
    (h : ∀ x, p x) : d1 α p :=
  funext fun x => propext ⟨fun _ => rfl, fun _ => h x⟩

theorem specializeAll {α : Type u} [Nonempty α] {p : α → Prop}
    (h : d1 α p) (x : α) : p x := Eq.mpr (congrFun h x) (show d0 from rfl)

private theorem pair {p q : Prop} (hp : p) (hq : q) : d3 p q :=
  funext fun f => congr (congrArg f (show p = d0 from propext ⟨fun _ => rfl,fun _ => hp⟩))
    (show q = d0 from propext ⟨fun _ => rfl,fun _ => hq⟩)

private theorem unpack {p q : Prop} (h : d3 p q) : p ∧ q :=
  ⟨Eq.mpr (congrFun h (fun x _ => x)) (show d0 from rfl),
   Eq.mpr (congrFun h (fun _ y => y)) (show d0 from rfl)⟩

private theorem introImp {p q : Prop} (h : p → q) : d4 p q :=
  propext ⟨fun hpq => (unpack hpq).left, fun hp => pair hp (h hp)⟩

private theorem modus {p q : Prop} (h : d4 p q) (hp : p) : q :=
  (unpack (show d3 p q from Eq.mpr h hp)).right

private theorem witness {α : Type u} [Nonempty α] {p : α → Prop} (x : α) (h : p x) : d6 α p :=
  introduceAll fun _ => introImp fun h' => modus (specializeAll h' x) h

theorem natInduction : d1 (Nat → Prop) (fun p =>
    d4 (d3 (p 0) (d1 Nat (fun n => d4 (p n) (p (Nat.succ n))))) (d1 Nat (fun n => p n))) :=
  introduceAll fun p => introImp fun h =>
    introduceAll (Nat.rec (motive := p) (unpack h).left
      (fun n ih => modus (specializeAll (unpack h).right n) ih))

theorem succNonzero : d1 Nat (fun n => d5 (Nat.succ n = 0)) :=
  introduceAll fun n => introImp fun h => False.elim (Nat.succ_ne_zero n h)

theorem succInjective : d1 Nat (fun m => d1 Nat (fun n =>
    (Nat.succ m = Nat.succ n) = (m = n))) :=
  introduceAll fun _ => introduceAll fun _ => propext ⟨Nat.succ.inj, congrArg Nat.succ⟩

theorem listRecursion (β : Type v) [Nonempty β] (α : Type u) [Nonempty α] :
    d1 β (fun b => d1 (α → List α → β → β) (fun f =>
      d6 (List α → β) (fun g => d3 (g [] = b)
        (d1 α (fun h => d1 (List α) (fun t => g (h :: t) = f h t (g t))))))) :=
  introduceAll fun b => introduceAll fun f =>
    witness (List.rec (motive := fun _ => β) b f)
      (pair rfl (introduceAll fun _ => introduceAll fun _ => rfl))

end Imports

namespace Library
open Ty Term

private def binder (n : String) (a : Ty) (f : Term → Term) :=
  (f (free ⟨n,a⟩)).abstractVar ⟨n,a⟩

private def symbol (lib : Library) (n : String) (a : Ty) : Check Term := do
  let some d := lib.definitions.find? (·.name == "Data.Bool." ++ n)
    | throw s!"missing Boolean definition {n}"
  d.instantiate a

local infixl:80 " ⋆ " => Term.app
local infix:60 " ≐ " => Term.eq

/-- Transcribe exactly the three Nat imports and list recursion, independent
    of article line numbers. No target is accepted as its own premise. -/
def withData (lib : Library) : Check Library := do
  let a := param "A"
  let b := param "B"
  let p := fn nat bool
  let f := fn a (fn (.list a) (fn b b))
  let g := fn (.list a) b
  let allOf := fun t => lib.symbol "!" (fn (fn t bool) bool)
  let allNat ← allOf nat
  let allPred ← allOf p
  let allA ← allOf a
  let allB ← allOf b
  let allL ← allOf (.list a)
  let allF ← allOf f
  let ex ← lib.symbol "?" (fn (fn g bool) bool)
  let conj ← lib.symbol "/\\\\" (fn bool (fn bool bool))
  let imp ← lib.symbol "==>" (fn bool (fn bool bool))
  let neg ← lib.symbol "~" (fn bool bool)
  let z := const "Number.Natural.zero" nat
  let s := const "Number.Natural.suc" (fn nat nat)
  let nil := const "HOL4.list.NIL" (.list a)
  let cons := const "HOL4.list.CONS" (fn a (fn (.list a) (.list a)))
  let induction := allPred ⋆ (binder "P" p fun u =>
    imp ⋆ (conj ⋆ (u ⋆ z) ⋆ (allNat ⋆ (binder "n" nat fun n =>
      imp ⋆ (u ⋆ n) ⋆ (u ⋆ (s ⋆ n))))) ⋆ (allNat ⋆ (binder "n" nat fun n => u ⋆ n)))
  let nonzero := allNat ⋆ (binder "n" nat fun n => neg ⋆ ((s ⋆ n) ≐ z))
  let injective := allNat ⋆ (binder "m" nat fun m =>
    allNat ⋆ (binder "n" nat fun n => ((s ⋆ m) ≐ (s ⋆ n)) ≐ (m ≐ n)))
  let recursion := allB ⋆ (binder "b" b fun base => allF ⋆ (binder "f" f fun step =>
    ex ⋆ (binder "g" g fun recFn => conj ⋆ ((recFn ⋆ nil) ≐ base) ⋆
      (allA ⋆ (binder "h" a fun h => allL ⋆ (binder "t" (.list a) fun t =>
        (recFn ⋆ (cons ⋆ h ⋆ t)) ≐ (step ⋆ h ⋆ t ⋆ (recFn ⋆ t))))))))
  let extra := [("natInduction",induction),("succNonzero",nonzero),
                ("succInjective",injective),("listRecursion",recursion)]
  let entries := extra.map fun (name,t) =>
    Binding.mk ("Imports." ++ name) (givenFact 0 ⟨[],t⟩) false
  return {lib with exports := lib.exports ++ entries}

end Library
end Hol2Lean
