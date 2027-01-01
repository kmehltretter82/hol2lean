import Hol2Lean.Parmove.Inputs
import Hol2Lean.Statements

/- The symbol table for parmove, and HOL4's facts about the library constants
   in it, proved for their Lean meanings. -/
namespace Hol2Lean.Parmove.Inputs.Library
open Classical
open scoped Hol2Lean.Replay

def library : Statements.Export where
  article := include_str "../../experiments/statements/parmoveLibrary.art"
  names := include_str "../../experiments/statements/parmoveLibrary.names"
  schemes := include_str "../../experiments/statements/parmoveLibrary.tsv"

def definitions : Statements.Export where
  article := include_str "../../experiments/statements/parmoveDefs.art"
  names := include_str "../../experiments/statements/parmoveDefs.names"
  schemes := include_str "../../experiments/statements/parmoveDefs.tsv"

def correctness : Statements.Export where
  article := include_str "../../experiments/statements/parmoveReplay.art"
  names := include_str "../../experiments/statements/parmoveReplay.names"
  schemes := include_str "../../experiments/statements/parmoveReplay.tsv"

/-- `WF` and `WFREC` only occur in HOL4's internal encodings of recursion. -/
def meanings : List (String × String) :=
  symbols ++ [("HOL4.relation.WF", "uninterpreted"), ("HOL4.relation.WFREC", "uninterpreted")]

def table := Statements.symbols [library, definitions, correctness] operators meanings

namespace Table
set_option linter.all false in
run_cmd do
  Statements.defineTable Library.table
end Table

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Library.table.table `Hol2Lean.Parmove.Inputs.Library.Table)
  ofExcept (Statements.checkDefined T [library, definitions] Lib.constructors ["=", "HOL4.min.==>"])
  Statements.proveAll library T Lib.proofs

end Hol2Lean.Parmove.Inputs.Library
