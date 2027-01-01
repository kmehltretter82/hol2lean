import Hol2Lean.Candle.Monadic.Alignment

/- Generate definitions from the prefix of holKernelProof. Include the
   complete theory in the same interpretation table. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Lean Faithful Standard
open Synth (H_type H_term H_update)
export Lib (cond optionCase lookup)

def source : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelProof.art"
  names := include_str "../../../../experiments/statements/holKernelProof.names"
  schemes := include_str "../../../../experiments/statements/holKernelProof.tsv"

def dependencies : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelProofLibrary.art"
  names := include_str "../../../../experiments/statements/holKernelProofLibrary.names"
  schemes := include_str "../../../../experiments/statements/holKernelProofLibrary.tsv"

def reflExport : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelRefl.art"
  names := include_str "../../../../experiments/statements/holKernelRefl.names"
  schemes := include_str "../../../../experiments/statements/holKernelRefl.tsv"

def transExport : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelTrans.art"
  names := include_str "../../../../experiments/statements/holKernelTrans.names"
  schemes := include_str "../../../../experiments/statements/holKernelTrans.tsv"

def complete : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelComplete.art"
  names := include_str "../../../../experiments/statements/holKernelComplete.names"
  schemes := include_str "../../../../experiments/statements/holKernelComplete.tsv"

def extraLibrary : Statements.Export where
  article := include_str "../../../../experiments/statements/holKernelExtraLibrary.art"
  names := include_str "../../../../experiments/statements/holKernelExtraLibrary.names"
  schemes := include_str "../../../../experiments/statements/holKernelExtraLibrary.tsv"

def listRel (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => r x y ∧ listRel r xs ys
  | _, _ => False

def disjoint (s t : α → Prop) := ∀ x, s x → ¬ t x

def listCompare (cmp : α → β → Ordering) : List α → List β → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => orderCase (cmp x y) .lt (listCompare cmp xs ys) .gt

def plan : Check Definitions.Plan := do
  let s := (← Monadic.plan).symbols
  let additional := [("HOL4.list.LIST_REL","listRel"), ("HOL4.pred_set.DISJOINT","disjoint"),
    ("HOL4.ternaryComparisons.list_compare","listCompare"), ("HOL4.holSyntaxExtra.FREES","h_frees"),
    ("HOL4.holSyntaxExtra.VARIANT'","h_variant")]
  -- The kernel also defines INST. Preserve the declaring namespace.
  let qualify : String × String → String × String := fun (n,v) =>
    if v == "uninterpreted" then (n,v)
    else if n.startsWith "HOL4.holSyntax." then (n,"Synth." ++ v)
    else if n.startsWith "HOL4.holKernel." then (n,"Monadic." ++ v)
    else (n,v)
  let base := Statements.symbols [source, dependencies, complete, extraLibrary]
    s.operators (s.constants.map qualify ++ additional)
  Definitions.generate {
    theory := "HOL4.holKernelProof"
    base
    datatypes := []
    importedCases := (← Monadic.config).importedCases } source

set_option linter.all false in
set_option Elab.async false in
run_cmd do
  let p ← ofExcept plan
  Definitions.emit p.defs

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable (← ofExcept plan).symbols
end Table

end Hol2Lean.Candle.Monadic.Proof
