import Hol2Lean.Candle.Synth.Induction

/- Independent of the handwritten holSyntax table. Every claim below is
   checked against the original article with the generated interpretation. -/
namespace Hol2Lean.Candle.Synth
open Faithful Standard
export Lib (cond invImage insert)

def internalFacts := ["update_TY_DEF", "update_ABSREP", "update_CONS_def", "tyvars_def_primitive",
  "axexts_of_upd_def_primitive", "conexts_of_upd_def_primitive"]

def extraProofs : List (String × String) := [
  ("type_induction", "exact fun P h => type_induct h.1 fun n l k => h.2 l k n"),
  ("type_Axiom", "exact fun f₀ f₁ => ⟨typeFold f₀ f₁, fun _ => rfl, fun n l => congrArg (f₁ n l) (typesFold_eq f₀ f₁ l)⟩"),
  ("domain_def", "clauses"), ("codomain_def", "clauses"),
  ("axexts_of_upd_ind", "intro P h u\n  cases u <;> simp_all [All]"),
  ("conexts_of_upd_ind", "intro P h u\n  cases u <;> simp_all [All]"),
  ("SIZEOF_VSUBST", "exact fun t i h => renamingSize t fun p m => h p.1 p.2 m"),
  ("sizeof_positive", "intro t\n  cases t <;> simp only [h_sizeof, lt_eq, add_eq, id, bit1, bit2] <;> omega"),
  ("VARIANT_PRIMES_def", "exact firstFresh"),
  ("PRIMED_NAME_EXISTS", "exact fresh_exists _v2 _v0 _v1"),
  ("VARIANT_THM", "exact fun t x a => (firstFresh t x a).1"),
  ("VFREE_IN_FINITE", "exact fun t => ⟨leaves t, fun _ h => free_mem t (comprehension_self (P := fun v => h_VFREE_IN v t) h)⟩"),
  ("VFREE_IN_FINITE_ALT", "exact fun t a => ⟨freeNames t, fun _ h => freeName_mem
    (comprehension_self (P := fun x => h_VFREE_IN (.Var (.implode x) a) t) h)⟩")]

def proofsFor (p : Definitions.Plan) : Check (List (String × String)) := do
  return extraProofs ++ (← Definitions.relationProofs p definitions) ++ inductionProofs p ++
    (p.defs.map fun d => (d.fact,d.proof)) ++ p.datatypes.flatMap Datatype.proofs

def constructorsFor (p : Definitions.Plan) : List (String × String) :=
  Faithful.constructors ++ [
    ("HOL4.holSyntaxLib.Clash","holSyntaxLib_result_11"), ("HOL4.holSyntaxLib.Result","holSyntaxLib_result_11"),
    ("HOL4.holSyntax.VARIANT_PRIMES","VARIANT_PRIMES_def")] ++
  p.constructors

namespace Library
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Synth.Table)
  Statements.proveAll library T Faithful.proofs
end Library

namespace Syntax
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Synth.Table)
  ofExcept (Statements.checkDefined T [library, definitions, termination] (constructorsFor p) ["=", "HOL4.min.==>"])
  Statements.proveAll definitions T (← ofExcept (proofsFor p)) internalFacts
end Syntax
end Hol2Lean.Candle.Synth
