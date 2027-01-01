import Hol2Lean.Candle.Monadic.Statement

namespace Hol2Lean.Candle.Monadic
open Lean

def sortRule : Alignment.Rule :=
  .specification "HOL4.mllist.sort" ["mllist_sort_PERM", "mllist_sort_SORTED"]

def libraryRules : List Alignment.Rule := [
  .datatype ["HOL4.one.one"] ["one_one"],
  .datatype ["HOL4.ml_monadBase.M_success", "HOL4.ml_monadBase.M_failure"]
    ["ml_monadBase_exc_11", "ml_monadBase_exc_distinct", "ml_monadBase_exc_induction",
     "ml_monadBase_exc_case_def"],
  sortRule]

def checkedLibrary : Check Statements.Table := do
  let lib ← base
  ({lib with schemes := library.schemes} : Statements.Symbols).table
    `Hol2Lean.Candle.Monadic.Library

namespace Library
run_cmd do
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  Alignment.audit (← ofExcept checkedLibrary)
    [⟨"holKernelLibrary", Monadic.library, `Hol2Lean.Candle.Monadic.Library, []⟩] libraryRules [S]
end Library

namespace Table
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Table)
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  let rules := Mappings.generated p [
    .arbitrary "HOL4.bool.ARB" "HOL4 leaves the value open. Lib.arb selects an inhabitant."]
  Alignment.audit T [⟨"holKernel", kernel, `Hol2Lean.Candle.Monadic.Facts, internalFacts p⟩]
    rules [S, ← ofExcept checkedLibrary] (Mappings.inventory p)
end Table
end Hol2Lean.Candle.Monadic
