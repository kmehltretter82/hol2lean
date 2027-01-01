import Hol2Lean.Generate
import experiments.«list-export».Signatures

namespace Hol2Lean.Replay

set_option maxHeartbeats 0 in
run_cmd do
  let r ← Lean.ofExcept (pilot (include_str "../experiments/list-export/hol4/listPilot.art") (some 9))
  unless r.blocked == ["REVERSE_APPEND"] do throwError "wrong missing dependency"
  elaborateReplay r

universe u
example : Fixture.appendNil.{u} := appendNil
example : Fixture.appendAssoc.{u} := appendAssoc

run_cmd do
  for n in [`Hol2Lean.Replay.n3451, `Hol2Lean.Replay.n7049, `Hol2Lean.Replay.reverseAppend] do
    if (← Lean.getEnv).contains n then throwError "unexpected declaration {n}"

end Hol2Lean.Replay
