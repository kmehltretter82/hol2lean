import Hol2Lean.Generate

namespace Hol2Lean.Replay

set_option maxHeartbeats 0 in
run_cmd do
  let input := include_str "../experiments/list-export/hol4/listPilot.art"
  elaborateReplay (← Lean.ofExcept (pilot input))

end Hol2Lean.Replay
