import Hol2Lean.Candle.Monadic.Proof.Order

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_TERM_UNION h_TERM_REMOVE h_ORDA h_TERM_IMAGE h_proves)

abbrev Ordered (l : List H_term) := l.Pairwise (fun a b => cmp a b = .lt)

def Covered (l r : List H_term) := ∀ x ∈ l, ∃ y ∈ r, cmp x y = .eq

theorem Covered.refl (l) : Covered l l := fun x h => ⟨x,h,cmpSelf x⟩

theorem cmpRev {x y} (h : cmp x y = .lt) : cmp y x = .gt :=
  (cmpSwap y x).trans (congrArg Ordering.swap h)

theorem cmpSymm {x y} (h : cmp x y = .eq) : cmp y x = .eq :=
  (cmpSwap y x).trans (congrArg Ordering.swap h)

theorem Covered.cons {l r x} (c : Covered l r) : Covered l (x::r) :=
  fun a h => (c a h).elim fun y k => ⟨y,.tail _ k.1,k.2⟩

theorem Covered.push {l r x y} (c : Covered l (y::r)) (h : cmp x y = .eq) :
    Covered (x::l) (y::r) :=
  fun a m => (List.mem_cons.mp m).elim (fun e => ⟨y,List.mem_cons_self,e.symm ▸ h⟩) (c a)

theorem Covered.drop {l r y} (c : Covered l (y::r)) (lt : ∀ a ∈ l, cmp y a = .lt) :
    Covered l r :=
  fun a m => (c a m).elim fun b k =>
    (List.mem_cons.mp k.1).elim (fun e => False.elim
      (Ordering.noConfusion ((lt a m).symm.trans (e ▸ cmpSymm k.2)))) (fun t => ⟨b,t,k.2⟩)

theorem leftNil (l) : h_TERM_UNION [] l = l := by rw [h_TERM_UNION]
theorem rightNil (l) : h_TERM_UNION l [] = l := by cases l <;> rw [h_TERM_UNION]

theorem mergeLT {x y} (l r) (h : cmp x y = .lt) :
    h_TERM_UNION (x::l) (y::r) = x :: h_TERM_UNION l (y::r) := by
  simp [h_TERM_UNION, letIn, cond, show h_ORDA [] x y = .lt from h]

theorem mergeGT {x y} (l r) (h : cmp x y = .gt) :
    h_TERM_UNION (x::l) (y::r) = y :: h_TERM_UNION (x::l) r := by
  simp [h_TERM_UNION, letIn, cond, show h_ORDA [] x y = .gt from h]

theorem mergeEQ {x y} (l r) (h : cmp x y = .eq) :
    h_TERM_UNION (x::l) (y::r) = x :: h_TERM_UNION l r := by
  simp [h_TERM_UNION, letIn, cond, show h_ORDA [] x y = .eq from h]

private theorem earlier {x y l} (h : cmp x y = .lt) (ok : Ordered (y::l)) :
    ∀ a ∈ y::l, cmp x a = .lt :=
  fun a m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ h)
    fun t => cmpTrans h ((List.pairwise_cons.mp ok).1 a t)

/-- A merge keeps the left representative on ties. Both inputs are
    represented up to alpha-equivalence, and each output came from an input. -/
structure Merged (l r u : List H_term) : Prop where
  ordered : Ordered u
  left : Covered l u
  right : Covered r u
  source : ∀ a ∈ u, a ∈ l ∨ a ∈ r

private theorem Merged.before {l r u x} (m : Merged l r u)
    (hl : ∀ a ∈ l, cmp x a = .lt) (hr : ∀ a ∈ r, cmp x a = .lt) : Ordered (x::u) :=
  .cons (fun a h => (m.source a h).elim (hl a) (hr a)) m.ordered

theorem merged : ∀ l r, Ordered l → Ordered r → Merged l r (h_TERM_UNION l r)
  | [], r, _, hr => (leftNil r).symm ▸ (show Merged [] r r from
      ⟨hr,(fun _ m => nomatch m),.refl _,fun _ h => .inr h⟩)
  | x::l, [], hl, _ => (rightNil (x::l)).symm ▸ (show Merged (x::l) [] (x::l) from
      ⟨hl,.refl _,(fun _ m => nomatch m),fun _ h => .inl h⟩)
  | x::l, y::r, hl, hr => by
    obtain ⟨lx,ls⟩ := List.pairwise_cons.mp hl
    obtain ⟨ry,rs⟩ := List.pairwise_cons.mp hr
    match e : cmp x y with
    | .lt =>
      rw [mergeLT l r e]
      let m := merged l (y::r) ls hr
      exact ⟨m.before lx (earlier e hr), m.left.cons.push (cmpSelf _), m.right.cons,
        fun a h => (List.mem_cons.mp h).elim (fun k => .inl (k.symm ▸ List.mem_cons_self))
          fun t => (m.source a t).imp_left (.tail _)⟩
    | .gt =>
      rw [mergeGT l r e]
      let m := merged (x::l) r hl rs
      have rev : cmp y x = .lt := (cmpSwap y x).trans (congrArg Ordering.swap e)
      exact ⟨m.before (earlier rev hl) ry, m.left.cons, m.right.cons.push (cmpSelf _),
        fun a h => (List.mem_cons.mp h).elim (fun k => .inr (k.symm ▸ List.mem_cons_self))
          fun t => (m.source a t).imp_right (.tail _)⟩
    | .eq =>
      rw [mergeEQ l r e]
      let m := merged l r ls rs
      exact ⟨m.before lx (fun z k => (cmpSame e z).trans (ry z k)),
        m.left.cons.push (cmpSelf _), m.right.cons.push (cmpSymm e),
        fun a h => (List.mem_cons.mp h).elim (fun k => .inl (k.symm ▸ List.mem_cons_self))
          fun t => (m.source a t).imp (.tail _) (.tail _)⟩
termination_by l r => l.length + r.length

/-- Prepending an ordered list of hypotheses replaces representatives and
    fills gaps in any ordered list that it covers. -/
theorem mergeCovered : ∀ l r, Ordered l → Ordered r → Covered r l → h_TERM_UNION l r = l
  | l, [], _, _, _ => rightNil _
  | [], y::_, _, _, k => (k y List.mem_cons_self).elim fun _ v => nomatch v.1
  | x::l, y::r, hl, hr, k => by
    obtain ⟨lx,ls⟩ := List.pairwise_cons.mp hl
    obtain ⟨ry,rs⟩ := List.pairwise_cons.mp hr
    match e : cmp x y with
    | .lt =>
      rw [mergeLT l r e, mergeCovered l (y::r) ls hr (k.drop (earlier e hr))]
    | .eq =>
      let kr : Covered r (x::l) := fun a m => k a (.tail _ m)
      rw [mergeEQ l r e, mergeCovered l r ls rs (kr.drop fun a m => (cmpSame e a).trans (ry a m))]
    | .gt =>
      obtain ⟨b,mb,eq⟩ := k y List.mem_cons_self
      have rev : cmp y x = .lt := (cmpSwap y x).trans (congrArg Ordering.swap e)
      exact False.elim (Ordering.noConfusion (eq.symm.trans (earlier rev hl b mb)))
termination_by l r => l.length + r.length

theorem removeEq (x) : ∀ l, h_term_remove x l = h_TERM_REMOVE x l
  | [] => by rw [h_term_remove, h_TERM_REMOVE]
  | y::l => by
    rw [h_term_remove, h_TERM_REMOVE]
    simp only [letIn, ordaEq, removeEq x l]
    by_cases h : h_TERM_REMOVE x l = l <;> simp [h, cond]

theorem removal (x) : ∀ l, (h_TERM_REMOVE x l).Sublist l
  | [] => by rw [h_TERM_REMOVE]; exact .slnil
  | y::l => by
    rw [h_TERM_REMOVE]
    by_cases h : cmp x y = .gt
    · simpa [letIn, cond, show h_ORDA [] x y = .gt from h] using (removal x l).cons_cons y
    · rw [letIn, cond, ite_eq_right h]
      by_cases k : cmp x y = .eq
      · rw [cond, ite_eq_left k]; exact .cons _ (.refl _)
      · rw [cond, ite_eq_right k]; exact .refl _

theorem removeOrdered {l} (x) (h : Ordered l) : Ordered (h_TERM_REMOVE x l) :=
  h.sublist (removal x l)

private theorem imageOrdered (f) : ∀ l, Ordered (h_TERM_IMAGE f l)
  | [] => by rw [h_TERM_IMAGE]; exact .nil
  | x::l => by
    rw [h_TERM_IMAGE]
    exact (merged [f x] _ (List.pairwise_singleton _ _) (imageOrdered f l)).ordered

theorem orderedProof {j p} (h : h_proves j p) : Ordered j.2 :=
  h (fun k _ => Ordered k.2)
    ⟨fun _ _ _ _ _ _ k => k.2.2,
     fun _ _ _ => List.pairwise_singleton _ _,
     fun _ _ _ _ _ => .nil,
     fun c d _ _ _ k => (merged _ _ (removeOrdered d k.1) (removeOrdered c k.2)).ordered,
     fun _ _ _ _ _ _ k => (merged _ _ k.1 k.2.1).ordered,
     fun _ _ _ _ _ => imageOrdered _ _,
     fun _ _ _ _ _ => imageOrdered _ _,
     fun _ _ _ _ _ _ _ k => (merged _ _ k.1 k.2.1).ordered,
     fun _ _ _ => .nil,
     fun _ _ _ => .nil⟩

end Hol2Lean.Candle.Monadic.Proof
