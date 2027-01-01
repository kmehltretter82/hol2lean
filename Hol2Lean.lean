import Hol2Lean.Certificates
import Hol2Lean.Audit
import Hol2Lean.Data

namespace Hol2Lean

run_cmd publish ``Replay.appendNil `Hol2Lean.APPEND_NIL
run_cmd publish ``Replay.appendAssoc `Hol2Lean.APPEND_ASSOC
run_cmd publish ``Replay.reverseAppend `Hol2Lean.REVERSE_APPEND

end Hol2Lean
