import Hol2Lean.Candle.Monadic.Proof.Grow

/- The definition rules check closedness and type variables. The type
   definition rule also sorts the type variables with a library sort, while
   the specification uses STRING_SORT. They agree on distinct names. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type h_typeof h_VFREE_IN h_tvars)

theorem freesinAll : ∀ t l, h_freesin l t ↔ ∀ n a, h_VFREE_IN (.Var n a) t → H_term.Var n a ∈ l
  | .Var n a, l => by
    rw [h_freesin]
    change h_term_mem _ _ ↔ _
    rw [Monadic.Facts.term_mem_thm]
    exact ⟨fun h _ _ e => (show H_term.Var n a = _ from e) ▸ h,fun h => h n a rfl⟩
  | .Const .., l => by rw [h_freesin]; exact ⟨(fun _ _ _ h => nomatch h),fun _ => trivial⟩
  | .Comb f x, l => by
    rw [h_freesin]
    simp only [freesinAll f, freesinAll x]
    exact ⟨fun h n a k => k.elim (h.1 n a) (h.2 n a),fun h => ⟨fun n a k => h n a (.inl k),
      fun n a k => h n a (.inr k)⟩⟩
  | .Abs v b, l => by
    rw [h_freesin]
    simp only [freesinAll b]
    exact ⟨fun h n a k => (List.mem_cons.mp (h n a k.2)).resolve_left fun e => k.1 e.symm,
      fun h n a k => by
        by_cases e : v = .Var n a
        · exact e ▸ List.mem_cons_self
        · exact .tail _ (h n a ⟨e,k⟩)⟩

theorem closedOf {t} (h : h_freesin [] t) : Synth.h_CLOSED t :=
  fun n a k => nomatch (freesinAll t []).mp h n a k

theorem tyvarsEq : ∀ a, h_tyvars a = Synth.h_tyvars a :=
  Synth.type_induct (fun n => by rw [h_tyvars, Synth.Syntax.tyvars_def.1]) fun n l ih => by
    rw [Monadic.Facts.tyvars_def, Synth.Syntax.tyvars_def.2]
    simp only [Synth.h_type_CASE, Monadic.Facts.mlstring_list_union_thm]
    induction l with
    | nil => rfl
    | cons x l jh =>
      have jh := jh fun a m => ih a (.tail _ m)
      change listUnion (h_tyvars x) _ = listUnion (Synth.h_tyvars x) _
      rw [ih x List.mem_cons_self]
      exact congrArg _ jh

theorem typeVars : ∀ t, h_type_vars_in_term t = h_tvars t
  | .Var _ a | .Const _ a => by rw [h_type_vars_in_term]; exact tyvarsEq a
  | .Comb f x | .Abs f x => by
    rw [h_type_vars_in_term, Monadic.Facts.mlstring_list_union_thm]
    simp only [typeVars f, typeVars x]
    rfl

theorem ltIrrefl : ∀ x, ¬stringLt x x
  | [], h => h
  | _::x, h => h.elim (Nat.lt_irrefl _) fun h => ltIrrefl x h.2

theorem ltTrans : ∀ {x y z}, stringLt x y → stringLt y z → stringLt x z
  | [], _::_, _::_, _, _ => trivial
  | a::x, b::y, c::z, h, k => by
    rcases h with h | ⟨rfl,h⟩ <;> rcases k with k | ⟨rfl,k⟩
    · exact .inl (Nat.lt_trans h k)
    · exact .inl h
    · exact .inl k
    · exact .inr ⟨rfl,ltTrans h k⟩

theorem ltTotal : ∀ x y, stringLt x y ∨ x = y ∨ stringLt y x
  | [], [] => .inr (.inl rfl)
  | [], _::_ => .inl trivial
  | _::_, [] => .inr (.inr trivial)
  | a::x, b::y => by
    rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
    · exact .inl (.inl h)
    · obtain rfl := UInt8.toNat_inj.mp h
      rcases ltTotal x y with h | rfl | h
      · exact .inl (.inr ⟨rfl,h⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨rfl,h⟩))
    · exact .inr (.inr (.inl h))

abbrev Increasing (l : List (List UInt8)) := l.Pairwise stringLt

/-- An increasing list is determined by its members. -/
theorem increasingEq : ∀ {l k}, Increasing l → Increasing k → (∀ x, x ∈ l ↔ x ∈ k) → l = k
  | [], [], _, _, _ => rfl
  | [], y::_, _, _, h => nomatch (h y).mpr List.mem_cons_self
  | x::_, [], _, _, h => nomatch (h x).mp List.mem_cons_self
  | x::l, y::k, hl, hk, h => by
    have hl := List.pairwise_cons.mp hl
    have hk := List.pairwise_cons.mp hk
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with e | m
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with e | n
        · exact e.symm
        · exact absurd (ltTrans (hl.1 y n) (hk.1 x m)) (ltIrrefl x)
    subst e
    refine congrArg _ (increasingEq hl.2 hk.2 fun z => ⟨fun m => ?_,fun m => ?_⟩)
    · exact (List.mem_cons.mp ((h z).mp (.tail _ m))).resolve_left
        fun e => ltIrrefl z (e ▸ hl.1 z m)
    · exact (List.mem_cons.mp ((h z).mpr (.tail _ m))).resolve_left
        fun e => ltIrrefl z (e ▸ hk.1 z m)

private theorem insertMember (x y : List UInt8) (l) : y ∈ inorderInsert x l ↔ y = x ∨ y ∈ l := by
  simp only [inorderInsert, List.mem_append, inFilter, List.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact .inr h.1
    · exact .inl h
    · exact .inr h.1
  · rintro (h | h)
    · exact .inr (.inl h)
    · rcases ltTotal y x with k | k | k
      · exact .inl ⟨h,k⟩
      · exact .inr (.inl k)
      · exact .inr (.inr ⟨h,k⟩)

theorem stringSortMember (x) : ∀ l, x ∈ stringSort l ↔ x ∈ l
  | [] => Iff.rfl
  | y::l => (insertMember y x (stringSort l)).trans
      ((or_congr Iff.rfl (stringSortMember x l)).trans List.mem_cons.symm)

theorem stringSortIncreasing : ∀ l, Increasing (stringSort l)
  | [] => .nil
  | x::l => by
    have ih := stringSortIncreasing l
    refine List.pairwise_append.mpr ⟨ih.sublist List.filter_sublist,
      List.pairwise_append.mpr ⟨List.pairwise_singleton _ _,ih.sublist List.filter_sublist,?_⟩,?_⟩
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp ha
      exact (inFilter.mp hb).2
    · intro a ha b hb
      have ha := (inFilter.mp ha).2
      rcases List.mem_append.mp hb with hb | hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ha
      · exact ltTrans ha (inFilter.mp hb).2

open Classical in
theorem sortAgrees {l : List (List UInt8)} (nd : l.Nodup) : sortList stringLe l = stringSort l := by
  have perm := List.mergeSort_perm l (fun a b => decide (stringLe a b))
  refine increasingEq ?_ (stringSortIncreasing l) fun x =>
    perm.mem_iff.trans (stringSortMember x l).symm
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (stringLe a b))
    (fun a b c u v => decide_eq_true (by
      rcases of_decide_eq_true u with rfl | u
      · exact of_decide_eq_true v
      · rcases of_decide_eq_true v with rfl | v
        · exact .inr u
        · exact .inr (ltTrans u v)))
    (fun a b => by
      rcases ltTotal a b with h | h | h
      · simp [stringLe, h]
      · simp [stringLe, h]
      · simp [stringLe, h]) l
  exact (sorted.and (perm.nodup_iff.mpr nd)).imp fun h => (of_decide_eq_true h.1).resolve_left h.2

end Hol2Lean.Candle.Monadic.Proof
