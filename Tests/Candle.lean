import Hol2Lean.Candle
import Hol2Lean.Candle.Direct
import Tests.CandleContext

namespace Hol2Lean.Candle

-- Independent API check. Both the state equality and the universal
-- success postcondition are part of the type.
private def Claim : Prop :=
  ∀ (c : List Update) (t : Term) (s : Refs) (r : Exc Thm HolExn) (s' : Refs),
    TERM standard c t ∧ STATE standard c s ∧ REFL t s = (r,s') →
    s' = s ∧ ∀ th, r = Exc.success th → THM standard c th

example : Claim := REFL_thm
example : Claim := REFL_thm_choiceFree

namespace Example

-- Compute the result of REFL for a term that uses constants introduced
-- by both a specification and a type definition. Get its derivability
-- from the imported theorem for an arbitrary oracle.
theorem consumer (oracle : Nat → Prop) :
    THM standard context (.sequent [] (equation argument argument)) :=
  let th := Thm.sequent [] (equation argument argument)
  let s := goodState oracle
  (REFL_thm context argument s (.success th) s ⟨argumentOk,valid oracle,rfl⟩).2 th rfl

end Example

private def expectFailure {α : Type} (r : Check α) (why : String) : Check Unit := do
  match r with
  | .error msg => unless msg.contains why do throw s!"expected '{why}', got '{msg}'"
  | .ok _ => throw s!"unexpected success, expected '{why}'"

private def negativeChecks : Check Unit := do
  let a ← Source.read Source.article.toUTF8
  let (m,e) := (a.checked.machine, a.target.entry)
  let refl := "HOL4.holKernel.REFL"
  let unknown := Source.schemes.replace (refl ++ "\t") "Test.unknown\t"
  expectFailure (Source.interpretation unknown) "missing HOL4 interpretation for Test.unknown"
  let v := a.interp.vocabulary
  let wrong := v.constants.map fun entry =>
    (entry.1, if entry.1 == refl then Ty.bool else entry.2)
  expectFailure (readArticle Source.article [] {v with constants := wrong})
    "HOL4.holKernel.REFL: expected instance"
  expectFailure (Source.checkInputs m (Source.inputs.filter (·.1 != 67298)))
    "missing Candle input at line 67298"
  let changed := givenFact e.proof.line {e.proof.seq with hyps := [e.proof.seq.goal]}
  expectFailure (Source.checkTarget {m with exports := #[⟨e.line,changed⟩]}) "expected Candle REFL_thm"
  -- The reference checker's extracted theorem has no derivation. Give
  -- these commands an explicit version before applying the v6 reader.
  let shortcut ← readArticle ("6\nversion\n" ++ include_str "candleShortcut.art") [] a.interp.vocabulary
  expectFailure (Source.checkTarget shortcut) "REFL and THM in the same import"
  let bad := Source.article.replace "\neqMp\n" "\nthm\n"
  expectFailure (Source.read bad.toUTF8) "line 1220 (thm)"

set_option maxHeartbeats 0 in
#eval IO.ofExcept negativeChecks

run_cmd do
  for n in [``REFL_thm_choiceFree, ``correspondence, ``ofCheckedExport,
      ``Inputs.provesRules, ``Inputs.termTypeOk, ``Standard.variantSpec,
      ``Inputs.safeMkEqOk, ``preservesStandard, ``Standard.sortLength, ``Standard.instSuccess,
      ``Standard.provesTyped, ``Example.valid, ``Example.argumentOk] do
    discard <| Lean.Elab.Command.liftCoreM (Audit.axioms n)
  for n in [``REFL_thm, ``Example.consumer] do
    let deps ← Lean.Elab.Command.liftCoreM (Audit.axioms n true)
    unless deps.contains ``Classical.choice do throwError "expected HOL4 classical input in {n}"

#print axioms REFL_thm
#print axioms REFL_thm_choiceFree
#print axioms Example.consumer
#print axioms ofCheckedExport

end Hol2Lean.Candle
