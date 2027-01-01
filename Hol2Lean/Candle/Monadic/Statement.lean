import Hol2Lean.Candle.Monadic.Definitions
import Hol2Lean.Candle.Monadic.Facts

/- Check the remaining exported facts against the same table used to
   certify the defining equations. A missing proof fails the build. -/
namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term H_update h_type_CASE h_term_CASE h_type_size h_term_size
  h_update_size h_typeof h_VFREE_IN add_eq)
export Lib (cond optionCase)

namespace Facts
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Table)
  let rest := otherNames p
  let skip := (kernel.names.splitOn "\n").filter fun n => !n.isEmpty && !rest.contains n
  Statements.proveAll kernel T (inductionProofs ++ recordProofs ++ extraProofs) skip
end Facts
end Hol2Lean.Candle.Monadic
