import Hol2Lean.Candle.Extensions

namespace Hol2Lean.Candle

/-- Independent of the article. Evaluate the operation on a well-typed
    term to identify its result and apply the reflexivity rule. -/
theorem REFL_thm_choiceFree
    (defs : Context) (tm : Term) (s : Refs) (res : Exc Thm HolExn) (s' : Refs) :
    TERM standard defs tm ∧ STATE standard defs s ∧ REFL tm s = (res, s') →
    s' = s ∧ ∀ th, res = .success th → THM standard defs th :=
  fun h =>
    let ok := preservesStandard initCtxt defs h.2.1.2.1 (initTheoryOk standard)
    let step := derivesREFL (o := standard) ok h.1 s
    let pair := step.1.symm.trans h.2.2
    ⟨(congrArg Prod.snd pair).symm, fun _ result =>
      Exc.success.inj ((congrArg Prod.fst pair).trans result) ▸ step.2⟩

end Hol2Lean.Candle
