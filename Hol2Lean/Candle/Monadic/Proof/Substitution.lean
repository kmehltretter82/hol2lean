import Hol2Lean.Candle.Monadic.Transport

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term h_term_ok h_VSUBST h_VFREE_IN)

theorem readFree (v : H_term) : ∀ t, h_VFREE_IN v t = freeIn (readTerm v) (readTerm t)
  | .Var .. | .Const .. => propext readInj.symm
  | .Comb f x => congr (congrArg Or (readFree v f)) (readFree v x)
  | .Abs _ t => congr (congrArg And (propext (not_congr readInj.symm))) (readFree v t)

/-- Both fresh-name searches stop at the least number of appended primes. -/
theorem readVariant (t x a) :
    Synth.h_VARIANT t x a = variantOf (readTerm t) x (readType a) :=
  let n := Synth.h_VARIANT_PRIMES t x a
  let m := primes (readTerm t) x (readType a)
  let hg := Synth.firstFresh t x a
  let hh := primes_spec (readTerm t) x (readType a)
  let no : Synth.fresh t x a m :=
    fun h => variantFresh (readTerm t) (.implode x) (readType a)
      (Eq.mpr (congrArg (fun z => freeIn (.var z (readType a)) (readTerm t)) hh.1) ((readFree _ _).mp h))
  let min : m ≤ n := Nat.le_of_not_gt fun h =>
    hg.1 ((readFree _ _).mpr (hh.2 _ h))
  let same := Nat.le_antisymm (Nat.le_of_not_gt fun h => no (hg.2 m h)) min
  (congrArg (fun k => MLString.implode (x ++ genlist (const 39) k)) same).trans hh.1.symm

abbrev Env := List (H_term × H_term)

private theorem readFilter (v : H_term) (i : Env) :
    filter (uncurry fun _ y => ¬y = readTerm v) (pairs readTerm i) =
      pairs readTerm (filter (uncurry fun _ y => ¬y = v) i) := by
  simp only [filter, pairs, List.filter_map, uncurry]
  exact congrArg (fun p => (i.filter p).map (Prod.map readTerm readTerm))
    (funext fun _ => decide_eq_decide.mpr (not_congr readInj))

theorem mapCond {α β} (f : α → β) (p : Prop) (a b) :
    f (Lib.cond p a b) = Lib.cond p (f a) (f b) := by
  by_cases h : p <;> simp [Lib.cond, h]

private theorem readCapture (v t : H_term) (i : Env) :
    existsIn (uncurry fun x y => freeIn (readTerm v) x ∧ freeIn y (readTerm t)) (pairs readTerm i) =
    existsIn (uncurry fun x y => h_VFREE_IN v x ∧ h_VFREE_IN y t) i :=
  propext ⟨fun h => h.elim fun _ e => (List.mem_map.mp e.1).elim fun p k =>
      ⟨p,k.1, (readFree _ _).mpr (k.2.symm ▸ e.2).1, (readFree _ _).mpr (k.2.symm ▸ e.2).2⟩,
    fun h => h.elim fun p k => ⟨_,List.mem_map.mpr ⟨p,k.1,rfl⟩,
      (readFree _ _).mp k.2.1,(readFree _ _).mp k.2.2⟩⟩

theorem readVsubst {s : Sig} : ∀ {t}, h_term_ok s t → ∀ i,
    readTerm (h_VSUBST i t) = vsubst (pairs readTerm i) (readTerm t)
  | .Var n a, _, i => (readLookup readTerm readInj (.Var n a) (.Var n a) i).trans (lookup_eq _ _ _).symm
  | .Const .., _, _ => rfl
  | .Comb f x, h, i =>
    congr (congrArg Term.comb (readVsubst (t := f) h.1 i)) (readVsubst (t := x) h.2.1 i)
  | .Abs v b, h, i => by
    obtain ⟨n,a,rfl,_,hb⟩ := (Synth.Syntax.term_ok_def.2.2.2 s v b).mp h
    rw [Synth.Syntax.VSUBST_def.2.2.2, readTerm, vsubst_abs, readFilter]
    simp only [readCapture, letIn, mapCond readTerm]
    simp only [uncurry, Synth.h_dest_var, readTerm, readVariant, readVsubst hb]
    rfl

end Hol2Lean.Candle.Monadic.Proof
