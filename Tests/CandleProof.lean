import Tests.CandleMonadic

/- Run one proof through five distinct kernel operations. Each call receives
   the theorems and the state returned by the calls before it. -/
namespace Hol2Lean.Candle.Monadic.Tests.Program
open Hol2Lean.Candle.Monadic.Proof
open Lean Lib
open Synth (H_term H_type H_update h_equation h_typeof h_TERM_UNION h_TERM_REMOVE h_ORDA)

/-- ASSUME twice, TRANS, then SYM. -/
noncomputable def chain (p q : H_term) : Op :=
  stExBind (h_ASSUME p) fun a =>
  stExBind (h_ASSUME q) fun b =>
  stExBind (h_TRANS a b) h_SYM

/-- Discharge one hypothesis of the chain with an instance of REFL. -/
noncomputable def program (p q x : H_term) : Op :=
  stExBind (chain p q) fun d =>
  stExBind (h_REFL x) fun e =>
  h_PROVE_HYP d e

/- Soundness uses nothing but the exported contracts, for every choice of
   terms and for failing runs too. -/
section Contracts
variable {c : List H_update} {s : H_hol_refs}

theorem chainSafe {p q} (hs : h_STATE c s) (hp : h_TERM c p) (hq : h_TERM c q) :
    Safe c s (chain p q) :=
  .bind (fun _ _ run => Facts.ASSUME_thm p s _ _ c ⟨run,hp,hs⟩) fun a ha =>
  .bind (fun _ _ run => Facts.ASSUME_thm q s _ _ c ⟨run,hq,hs⟩) fun b hb =>
  .bind (fun _ _ run => Facts.TRANS_thm c a b s _ _ ⟨ha,hb,hs,run⟩) fun d hd =>
  fun _ _ run => Facts.SYM_thm d s _ _ c ⟨run,hd,hs⟩

theorem programSafe {p q x} (hs : h_STATE c s) (hp : h_TERM c p) (hq : h_TERM c q)
    (hx : h_TERM c x) : Safe c s (program p q x) :=
  .bind (chainSafe hs hp hq) fun d hd =>
  .bind (fun _ _ run => Facts.REFL_thm c x s _ _ ⟨hx,hs,run⟩) fun e he =>
  fun _ _ run => Facts.PROVE_HYP_thm _ c d e s _ _ ⟨hd,he,hs,run⟩

end Contracts

/- Exact results for p := (x = x) and q := (x = y), in every valid state. -/
section Results
variable {c : List H_update} {s : H_hol_refs} {x y : H_term}

private theorem compareRight (g a b) : cmp (.Comb g a) (.Comb g b) = cmp a b := by
  rw [cmp, h_ORDA]
  simp [letIn, cond, show h_ORDA [] g g = .eq from cmpSelf g]

private theorem assumed (hs : h_STATE c s) (hx : h_TERM c x) (hy : h_TERM c y)
    (e : h_typeof x = h_typeof y) :
    h_ASSUME (h_equation x y) s =
      (.success (.Sequent [h_equation x y] (h_equation x y)),s) := by
  have formula : h_typeof (h_equation x y) = h_bool_ty := rfl
  rw [assumeRun (eqTerm (standardSig hs.2.1) hx hy e) hs, cond, ite_eq_left formula]
  rfl

private theorem order (x y) : cmp (h_equation x x) (h_equation x y) = cmp x y :=
  compareRight (.Comb (equals (h_typeof x)) x) x y

/-- Without the last two calls the result still depends on x = x. -/
theorem chainRun (hs : h_STATE c s) (hx : h_TERM c x) (hy : h_TERM c y)
    (e : h_typeof x = h_typeof y) :
    chain (h_equation x x) (h_equation x y) s =
      (.success (.Sequent (h_term_union [h_equation x x] [h_equation x y]) (h_equation y x)),s) := by
  have mid : h_aconv x x := (aconvEq hx hx).mpr (alphaRefl x)
  rw [chain, bindSuccess (assumed hs hx hx rfl), bindSuccess (assumed hs hx hy e),
    bindSuccess (a := .Sequent (h_term_union [h_equation x x] [h_equation x y]) (h_equation x y))
      (by rw [transOnEquations, cond, ite_eq_left mid]; rfl), symRun _ _ _ e]
  rfl

theorem keepsBoth (h : cmp x y = .lt) :
    h_term_union [h_equation x x] [h_equation x y] = [h_equation x x,h_equation x y] := by
  rw [unionEq, mergeLT [] [] ((order x y).trans h), leftNil]

/-- The discharge removes x = x whichever way the kernel orders the two
    hypotheses. It only needs x and y to differ by more than bound names. -/
private theorem discharged (h : cmp x y ≠ .eq) :
    h_term_union [] (h_term_remove (h_equation x x)
      (h_term_union [h_equation x x] [h_equation x y])) = [h_equation x y] := by
  have self := cmpSelf (h_equation x x)
  rw [unionEq, unionEq, removeEq, leftNil]
  match k : cmp x y with
  | .eq => exact absurd k h
  | .lt =>
    rw [mergeLT [] [] ((order x y).trans k), leftNil, h_TERM_REMOVE]
    simp [letIn, cond, show h_ORDA [] (h_equation x x) (h_equation x x) = .eq from self]
  | .gt =>
    rw [mergeGT [] [] ((order x y).trans k), rightNil, h_TERM_REMOVE, h_TERM_REMOVE]
    simp [letIn, cond, show h_ORDA [] (h_equation x x) (h_equation x x) = .eq from self,
      show h_ORDA [] (h_equation x x) (h_equation x y) = .gt from (order x y).trans k]

theorem programRun (hs : h_STATE c s) (hx : h_TERM c x) (hy : h_TERM c y)
    (e : h_typeof x = h_typeof y) (ne : cmp x y ≠ .eq) :
    program (h_equation x x) (h_equation x y) x s =
      (.success (.Sequent [h_equation x y] (h_equation y x)),s) := by
  rw [program, bindSuccess (chainRun hs hx hy e), bindSuccess (reflResult hx hs).1]
  exact congrArg (fun l => (Exc.success (H_thm.Sequent l (h_equation y x)),s)) (discharged ne)

/-- A failing TRANS stops the program. The remaining calls never run. -/
theorem mismatch (hs : h_STATE c s) (hx : h_TERM c x) (hy : h_TERM c y) (ne : cmp x y ≠ .eq) :
    program (h_equation x x) (h_equation y y) x s = (.failure (.Failure (lit "TRANS")),s) := by
  have no : ¬ h_aconv x y := fun h => ne ((cmpEq x y).mpr ((aconvEq hx hy).mp h))
  have stop : chain (h_equation x x) (h_equation y y) s = (.failure (.Failure (lit "TRANS")),s) := by
    rw [chain, bindSuccess (assumed hs hx hx rfl), bindSuccess (assumed hs hy hy rfl), stExBind,
      transOnEquations, cond, ite_eq_right no]
    rfl
  rw [program, stExBind, stop]

end Results

/- The trace of the plan, from the initial theory with an arbitrary oracle. -/
section Initial
open Synth (h_init_ctxt)
open Tests.Initial (state valid)

private def a := H_type.Tyvar (lit "A")
private def x := H_term.Var (lit "x") a
private def y := H_term.Var (lit "y") a

private theorem okX : h_TERM h_init_ctxt x := varOk _ _
private theorem okY : h_TERM h_init_ctxt y := varOk _ _

private theorem before : cmp x y = .lt := by
  rw [cmp, x, y, h_ORDA, Synth.h_ORDAV, termRead]
  decide

private theorem differ : cmp x y ≠ .eq := before ▸ nofun

example (o) : program (h_equation x x) (h_equation x y) x (state o) =
    (.success (.Sequent [h_equation x y] (h_equation y x)),state o) :=
  programRun (valid o) okX okY rfl differ

theorem programDerives (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [h_equation x y] (h_equation y x)) :=
  (programSafe (valid o) (eqTerm initStd okX okX rfl) (eqTerm initStd okX okY rfl) okX _ _
    (programRun (valid o) okX okY rfl differ)).2 _ rfl

example (o) : chain (h_equation x x) (h_equation x y) (state o) =
    (.success (.Sequent [h_equation x x,h_equation x y] (h_equation y x)),state o) :=
  keepsBoth before ▸ chainRun (valid o) okX okY rfl

example (o) : program (h_equation x x) (h_equation y y) x (state o) =
    (.failure (.Failure (lit "TRANS")),state o) :=
  mismatch (valid o) okX okY differ

end Initial

/- The soundness proofs reach the operations through their exported contracts
   and through no other theorem about the kernel. -/
private def kernelTheorems (names : List Name) : Elab.Command.CommandElabM (List Name) := do
  let mut found := []
  for n in names do
    for d in ((← getConstInfo n).value! (allowOpaque := true)).getUsedConstants do
      if `Hol2Lean.Candle.Monadic.Proof |>.isPrefixOf d then
        if let .thmInfo _ ← getConstInfo d then found := d :: found
  return found.eraseDups

private theorem direct {c s t} (hs : h_STATE c s) (h : h_THM c t) : Safe c s (h_SYM t) :=
  let _ := hs
  symCorrect h s

run_cmd do
  let contracts := [``Facts.ASSUME_thm, ``Facts.TRANS_thm, ``Facts.SYM_thm, ``Facts.REFL_thm,
    ``Facts.PROVE_HYP_thm]
  let used ← kernelTheorems [``chainSafe, ``programSafe]
  unless used.length == 6 && (``Safe.bind :: contracts).all used.contains do
    throwError "expected exactly the five contracts, got {used}"
  -- The same check notices a proof that skips the contract of SYM.
  unless (← kernelTheorems [``direct]) == [``symCorrect] do throwError "missed a shortcut"
  for n in [``programSafe, ``programRun, ``chainRun, ``mismatch] do
    discard <| Statements.checkedAxioms n

end Hol2Lean.Candle.Monadic.Tests.Program
