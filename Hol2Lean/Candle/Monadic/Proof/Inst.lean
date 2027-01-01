import Hol2Lean.Candle.Monadic.Proof.Substitution

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_term_ok h_type_ok h_INST_CORE h_sizeof h_VSUBST)

private def convert : Result H_term → Result Term
  | .result t => .result (readTerm t)
  | .clash t => .clash (readTerm t)

private theorem convertOk (t) : convert (.result t) = .result (readTerm t) := rfl
private theorem convertBad (t) : convert (.clash t) = .clash (readTerm t) := rfl

private theorem convertValue (r) : readTerm (Result.value r) = (convert r).value := by
  cases r <;> rfl
private theorem convertSuccess (r) : isResult r = isResult (convert r) := by
  cases r <;> rfl
private theorem convertClash (r) : isClash r = isClash (convert r) := by
  cases r <;> rfl
private theorem convertName (r) (v) : (clashed r = v) = (clashed (convert r) = readTerm v) := by
  cases r <;> exact propext readInj.symm

private abbrev Sub := List (H_type × H_type)
private def Agrees (i : Sub) (t : H_term) :=
  ∀ e, convert (h_INST_CORE e i t) = instCoreOf (pairs readTerm e) (pairs readType i) (readTerm t)

private theorem instVariable (i n a) : Agrees i (.Var n a) := by
  intro e
  rw [h_INST_CORE, readTerm, instCoreOf, instCore]
  have test (x y : H_term) : (revAssocd x e y = y) =
      (Standard.lookup (readTerm x) (readTerm y) (pairs readTerm e) = readTerm y) := by
    rw [lookup_eq, ← readLookup readTerm readInj, readInj]
  simp only [letIn, mapCond convert, convertOk, convertBad, test, readTerm, readSubst, instVar, Matches, after]
  simp [Lib.cond]
  split <;> simp_all

private theorem comb {i f x} (hf : Agrees i f) (hx : Agrees i x) : Agrees i (.Comb f x) := by
  intro e
  rw [Synth.Syntax.INST_CORE_def.2.2.1, readTerm, instCore_comb]
  simp only [letIn, mapCond convert, convertClash, convertOk, readTerm, convertValue, hf e, hx e]

private theorem binder {i n a b s} (ok : h_term_ok s b) (body : Agrees i b)
    (retry : ∀ y, Agrees i (h_VSUBST [(.Var y a,.Var n a)] b)) :
    Agrees i (.Abs (.Var n a) b) := by
  intro e
  rw [Synth.Syntax.INST_CORE_def.2.2.2, readTerm, instCore_abs]
  simp only [letIn, uncurry, Synth.h_dest_var, mapCond convert, convertSuccess, convertName,
    convertOk, readTerm, convertValue, body _, retry _ _, readVsubst ok, readVariant, readSubst, destVar]
  simp only [pairs, List.map_cons, Prod.map_apply, List.map_nil, readTerm, readSubst]

theorem renameOk {s b a} (std : Synth.h_is_std_sig s)
    (ha : h_type_ok s.1 a) (ok : h_term_ok s b) (x y) :
    h_term_ok s (h_VSUBST [(.Var y a,.Var x a)] b) :=
  let ht := (readOk s b).mp ok
  let good : Good (readSig s) [] := fun _ _ h => nomatch h
  let g := good.rename x y ((readTypeOk s.1 a).mp ha)
  (readOk _ _).mpr (Eq.mpr (congrArg (TermOk (readSig s)) (readVsubst ok _))
    (substTyped (ht.inspect (readStd std)).1 ht g).1)

private theorem core {s} (std : Synth.h_is_std_sig s) (i : Sub) : ∀ t, h_term_ok s t → Agrees i t
  | .Var n a, _ => instVariable i n a
  | .Const n a, _ => fun e => by simp [convert, h_INST_CORE, readTerm, instCoreOf, instCore, readSubst]
  | .Comb f x, h => comb (core std i f h.1) (core std i x h.2.1)
  | .Abs v b, h =>
    (Synth.Syntax.term_ok_def.2.2.2 s v b |>.mp h).elim fun n k => k.elim fun a z =>
      z.1.symm ▸ binder z.2.2 (core std i b z.2.2) (fun y =>
        core std i _ (renameOk std z.2.1 z.2.2 n y))
termination_by t => h_sizeof t
decreasing_by all_goals simp only [h_sizeof, Synth.renameSize, Synth.add_eq, id, bit1, bit2] <;> omega

theorem readInst {s t} (std : Synth.h_is_std_sig s) (ok : h_term_ok s t) (i : Sub) :
    readTerm (Synth.h_INST i t) = inst (pairs readType i) (readTerm t) :=
  (convertValue _).trans (congrArg Result.value (core std i t ok []))

/-- After a successful instantiation the result has the instantiated type and
    contains every free variable of the input with its new type. -/
theorem instFacts {s t i e u} (std : Synth.h_is_std_sig s) (ok : h_term_ok s t)
    (good : GoodTypes (readSig s).1 (pairs readType i)) (run : h_INST_CORE e i t = .result u) :
    Synth.h_typeof u = Synth.h_TYPE_SUBST i (Synth.h_typeof t) ∧
      ∀ n b, Synth.h_VFREE_IN (.Var n b) t →
        revAssocd (H_term.Var n (Synth.h_TYPE_SUBST i b)) e (.Var n b) = .Var n b ∧
        Synth.h_VFREE_IN (.Var n (Synth.h_TYPE_SUBST i b)) u := by
  have ht := (readOk s t).mp ok
  have same : instCore (pairs readType i) (pairs readTerm e) (readTerm t) = .result (readTerm u) :=
    (core std i t ok e).symm.trans (by rw [run]; rfl)
  have k := instCarries good ⟨ht,(ht.inspect (readStd std)).1⟩ same
  refine ⟨?_,fun n b f => ?_⟩
  · have e := k.1.type
    rw [← readTypeof, ← readTypeof, ← readSubst] at e
    have := congrArg writeType e
    rwa [writeRead, writeRead] at this
  · rw [readFree] at f
    have m := k.2 n (readType b) f
    rw [after, ← readSubst] at m
    refine ⟨readInj.mp ?_,(readFree _ _).symm ▸ m.2⟩
    have w : Standard.lookup _ _ _ = _ := m.1
    rw [after, ← readSubst] at w
    rw [readLookup readTerm readInj, ← lookup_eq]
    exact w

/-- Instantiation from an empty environment never ends in a clash. -/
theorem rootResult {s t i} (std : Synth.h_is_std_sig s) (ok : h_term_ok s t)
    (good : GoodTypes (readSig s).1 (pairs readType i)) :
    h_INST_CORE [] i t = .result (Synth.h_INST i t) := by
  have ht := (readOk s t).mp ok
  have e : convert (h_INST_CORE [] i t) = .result _ :=
    (core std i t ok []).trans (instSuccess good ⟨ht,(ht.inspect (readStd std)).1⟩)
  change _ = Result.result (h_INST_CORE [] i t).value
  cases k : h_INST_CORE [] i t with
  | result => rfl
  | clash => rw [k] at e; exact nomatch e

end Hol2Lean.Candle.Monadic.Proof
