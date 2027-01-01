import Hol2Lean.Parmove.Direct
import Hol2Lean.Parmove.Faithful

/- HOL4's own statement of parmove_correct, read from its export and proved by
   the direct Lean proof. -/
namespace Hol2Lean.Parmove.Inputs.Statement
open Classical
open scoped Hol2Lean.Replay

/-- The choice of equality test on registers does not matter. -/
theorem correct_any {α : Type u} {β : Type v} [DecidableEq α] {j : DecidableEq (Option α)}
    (xs : List (α × α)) (h : Parmove.windmill xs) (ρ : Option α → β) :
    Parmove.eqenv (Parmove.seqsem (Parmove.parmove xs) ρ)
      (Parmove.parsem (xs.map fun (x, y) => (some x, some y)) ρ) := by
  refine cast ?_ (Parmove.correct xs h ρ)
  congr <;> exact Subsingleton.elim _ _

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept (Library.table.table `Hol2Lean.Parmove.Inputs.Library.Table)
  Statements.proveAll Library.correctness T [("parmove_correct", "exact fun h ρ => correct_any _ h ρ")]

end Hol2Lean.Parmove.Inputs.Statement
