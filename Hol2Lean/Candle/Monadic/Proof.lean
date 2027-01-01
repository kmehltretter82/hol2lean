import Hol2Lean.Candle.Monadic.Alignment

/- The Candle replay slice ends immediately before REFL_thm. Keep every
   as-yet unproved statement as a proposition with a translation certificate. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Lean Faithful Standard
open Synth (H_type H_term H_update h_type_size add_eq)
export Lib (cond optionCase lookup)

def source : Statements.Export where
  article := include_str "../../../experiments/statements/holKernelProof.art"
  names := include_str "../../../experiments/statements/holKernelProof.names"
  schemes := include_str "../../../experiments/statements/holKernelProof.tsv"

def dependencies : Statements.Export where
  article := include_str "../../../experiments/statements/holKernelProofLibrary.art"
  names := include_str "../../../experiments/statements/holKernelProofLibrary.names"
  schemes := include_str "../../../experiments/statements/holKernelProofLibrary.tsv"

def listCompare (cmp : α → β → Ordering) : List α → List β → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => orderCase (cmp x y) .lt (listCompare cmp xs ys) .gt

def plan : Check Definitions.Plan := do
  let s := (← Monadic.plan).symbols
  let additional := [("HOL4.ternaryComparisons.list_compare","listCompare"), ("HOL4.holSyntaxExtra.FREES","h_frees"),
    ("HOL4.holSyntaxExtra.VARIANT'","h_variant")]
  -- The kernel also defines INST. Preserve the declaring namespace.
  let qualify : String × String → String × String := fun (n,v) =>
    if v == "uninterpreted" then (n,v)
    else if n.startsWith "HOL4.holSyntax." then (n,"Synth." ++ v)
    else if n.startsWith "HOL4.holKernel." then (n,"Monadic." ++ v)
    else (n,v)
  let base := Statements.symbols [source, dependencies] s.operators (s.constants.map qualify ++ additional)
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

theorem freeInAll (v t : H_term) : h_vfree_in v t = Synth.h_VFREE_IN v t := by
  induction t <;> simp_all [h_vfree_in, Synth.h_VFREE_IN, termEq, eq_comm]

def libraryProofs : List (String × String) := [
  ("alist_ALOOKUP_def","repeat' first | rfl | apply And.intro | intro"),
  ("ternaryComparisons_list_compare_def","repeat' first | rfl | apply And.intro | intro"),
  ("holSyntaxExtra_FREES_def","intro t; cases t <;> simp only [h_frees, Synth.h_term_CASE,
    Monadic.Facts.term_list_union_thm, Monadic.Facts.term_list_subtract_thm]"),
  ("holSyntaxExtra_VARIANT'_def","intro v l; rw [← funext (freeInAll v)]
  cases v <;> rw [h_variant] <;> rfl")]

def proofList (p : Definitions.Plan) :=
  (p.defs.map fun d => (d.fact,d.proof)) ++ inductionGroup ["term_type"] "h_my_term_size x" 1 ++
    [("vfree_in_eq","exact funext fun v => funext (freeInAll v)"),
     ("variant_eq","rfl"), ("frees_thm","exact fun _ => rfl")]

def internal := ["term_type_def_primitive"]

namespace Facts
set_option linter.all false in
set_option Elab.async false in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Proof.Table)
  let proofs := proofList p
  let skip := (source.names.splitOn "\n").filter (fun n => !n.isEmpty && (proofs.lookup n).isNone)
  Statements.proveAll dependencies T libraryProofs
  Statements.proveAll source T proofs skip
  Statements.stateAll source T (internal ++ proofs.map Prod.fst)
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  let K ← ofExcept ((← ofExcept Monadic.plan).symbols.table `Hol2Lean.Candle.Monadic.Table)
  let here ← getCurrNamespace
  Alignment.audit T [
    ⟨"holKernelProofLibrary", dependencies, here, []⟩,
    ⟨"holKernelProof", source, here, internal⟩]
    (Mappings.generated p []) [S,K] (Mappings.inventory p)
end Facts

end Hol2Lean.Candle.Monadic.Proof
