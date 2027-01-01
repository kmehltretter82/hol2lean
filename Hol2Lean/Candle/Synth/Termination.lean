import Hol2Lean.Candle.Synth.Facts

/- Check the actual HOL4 termination theorems under the generated table,
   independently of the decreasing obligations created by Lean. -/
namespace Hol2Lean.Candle.Synth
open Faithful Standard
export Lib (cond invImage)

theorem wf_measure (f : α → Nat) : WellFounded (invImage Nat.lt f) :=
  (measure f).wf

theorem lt_eq (x y : Nat) : Nat.lt x y = (x < y) := rfl

def terminationProofs (p : Definitions.Plan) : List (String × String) :=
  [("relation_WF_DEF", "exact fun R => propext (wf_def R)"), ("prim_rec_measure_def", "rfl")] ++
  (p.defs.filter (·.measure.isSome)).map fun d =>
    ((d.fact.dropEnd 4).toString ++ "_termination",
     "refine ⟨wf_measure _, ?_⟩
  simp only [All, Imp, Prod.mk.injEq, and_imp, measureOf, invImage, compose, uncurry, holds, listSet, id]
  repeat' apply And.intro
  all_goals intros
  all_goals subst_vars
  all_goals simp only [lt_eq, h_type_size, h_term_size, h_sizeof, renameSize, listSize, add_eq, id, bit1, bit2]
  all_goals try have := listSize_mem (f := h_type_size) ‹_ ∈ _›
  all_goals omega")

namespace Table
set_option linter.all false in
open Lean in
run_cmd Statements.defineTable (← ofExcept plan).symbols
end Table

namespace Ends
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Synth.Table)
  Statements.proveAll termination T (terminationProofs p)
end Ends
end Hol2Lean.Candle.Synth
