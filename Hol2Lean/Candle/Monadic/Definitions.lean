import Hol2Lean.Candle.Monadic.Instantiation

namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN)
export Lib (cond optionCase)

def internalFacts (p : Definitions.Plan) :=
  (p.datatypes.flatMap fun d => ["_TY_DEF", "_ABSREP", "_CONS_def"].map (d.hol ++ ·)) ++
    ["tyvars_def_primitive", "type_vars_in_term_def_primitive", "type_of_def_primitive",
      "MK_COMB_def_primitive", "frees_def_primitive"]

def definingProofs (p : Definitions.Plan) :=
  (p.defs.map fun d => (d.fact,d.proof)) ++ p.datatypes.flatMap Datatype.proofs

def otherNames (p : Definitions.Plan) :=
  (kernel.names.splitOn "\n").filter fun n =>
    !n.isEmpty && !(internalFacts p).contains n && ((definingProofs p).lookup n).isNone

namespace Table
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd Statements.defineTable (← ofExcept plan).symbols
end Table

namespace Facts
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Table)
  Statements.proveAll kernel T (definingProofs p) (internalFacts p ++ otherNames p)
end Facts
end Hol2Lean.Candle.Monadic
