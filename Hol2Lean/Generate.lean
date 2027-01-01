import Lean
import Hol2Lean.Replay
import Hol2Lean.Semantics
import Hol2Lean.Imports

namespace Hol2Lean
open Lean Elab Command

def elaborateReplay (r : Replay) : CommandElabM Unit := do
  for source in r.declarations do
    let cmd ← ofExcept (Parser.runParserCategory (← getEnv) `command source)
    elabCommand cmd

def pilot (input : String) (withhold : Option Nat := none) : Check Replay := do
  replay (← readArticle input) withhold

/-- Expose the kernel type of the checked root verbatim. -/
def publish (root target : Name) : CommandElabM Unit := do
  let info ← getConstInfo root
  liftCoreM <| addDecl (.thmDecl {
    name := target
    levelParams := info.levelParams
    type := info.type
    value := mkConst root (info.levelParams.map Level.param)
  })

end Hol2Lean
