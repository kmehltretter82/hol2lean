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

private theorem renameOk {s b a} (std : Synth.h_is_std_sig s)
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

end Hol2Lean.Candle.Monadic.Proof
