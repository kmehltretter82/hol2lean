import Hol2Lean.Candle.Generated
import Hol2Lean.Candle.Extensions

namespace Hol2Lean.Candle

/-- The HOL4 derivation of holKernelProof.REFL_thm, specialized to
    Candle's standard syntax. The theory extension law is proved for
    all five update rules in Hol2Lean.Candle.Extensions. -/
theorem REFL_thm (defs : Context) (tm : Term) (s : Refs) (res : Exc Thm HolExn) (s' : Refs) :
    TERM standard defs tm ∧ STATE standard defs s ∧ REFL tm s = (res, s') →
    s' = s ∧ ∀ th, res = .success th → THM standard defs th :=
  Replay.reflThm standard preservesStandard defs tm s res s'

end Hol2Lean.Candle
