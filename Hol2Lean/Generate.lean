import Lean
import Hol2Lean.Replay
import Hol2Lean.Semantics
import Hol2Lean.Imports
import Hol2Lean.Decoder

namespace Hol2Lean
open Lean Elab Command

-- Generated commands have no editor location in the importing file. Recording
-- overlapping info trees here makes the indexer quadratic on large articles.
def elaborateDeclarations (declarations : Array String) : CommandElabM Unit := withEnableInfoTree false do
  for source in declarations do
    let cmd ← ofExcept (Parser.runParserCategory (← getEnv) `command source)
    elabCommand cmd

def elaborateReplay (r : Replay) : CommandElabM Unit := elaborateDeclarations r.declarations

def pilot (input : String) (withhold : Option Nat := none) : Check Replay := do
  replay (← readBytes input.toUTF8).machine withhold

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
