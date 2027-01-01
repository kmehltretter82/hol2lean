import Hol2Lean.Candle.Monadic.Proof.Rules

namespace Hol2Lean.Candle.Monadic.Proof
open Lean Faithful Standard
open Synth (H_type H_term H_update h_type_size add_eq)

def libraryProofs : List (String × String) := [
  ("list_LIST_REL_def","exact ⟨rfl,rfl,rfl,rfl⟩"),
  ("pred_set_DISJOINT_ALT","exact fun _ _ => rfl"),
  ("alist_ALOOKUP_def","repeat' first | rfl | apply And.intro | intro"),
  ("ternaryComparisons_list_compare_def","repeat' first | rfl | apply And.intro | intro"),
  ("holSyntaxExtra_FREES_def","intro t; cases t <;> simp only [h_frees, Synth.h_term_CASE,
    Monadic.Facts.term_list_union_thm, Monadic.Facts.term_list_subtract_thm]"),
  ("holSyntaxExtra_VARIANT'_def","intro v l; rw [← funext (freeInAll v)]
  cases v <;> rw [h_variant] <;> rfl")]

def proofList (p : Definitions.Plan) :=
  (p.defs.map fun d => (d.fact,d.proof)) ++ inductionGroup ["term_type"] "h_my_term_size x" 1 ++
    [("REFL_thm","exact fun h => reflDerivable h.1 h.2.1 h.2.2"),
     ("TRANS_thm","exact fun h => transDerivable h.1 h.2.1 h.2.2.2"),
     ("SYM_thm","exact fun h => symCorrect h.2.1 _ _ _ h.1"),
     ("ASSUME_thm","exact fun h => assumeCorrect h.2.1 h.2.2 h.1"),
     ("PROVE_HYP_thm","exact fun h => hypCorrect h.1 h.2.1 h.2.2.1 h.2.2.2"),
     ("EQ_MP_thm","exact fun h => eqMpCorrect h.1 h.2.1 _ _ _ h.2.2.2"),
     ("DEDUCT_ANTISYM_RULE_thm","exact fun h => deductCorrect h.1 h.2.1 h.2.2.1 _ _ h.2.2.2"),
     ("BETA_thm","exact fun h => betaCorrect h.2.1 h.2.2 _ _ h.1"),
     ("ABS_thm","exact fun h => absCorrect h.2.1 h.2.2.1 h.2.2.2 _ _ h.1"),
     ("MK_COMB_thm","exact fun h => combCorrect h.1 h.2.1 h.2.2.1 _ _ h.2.2.2"),
     ("ALPHA_THM_thm","exact fun h => alphaCorrect h.1 h.2.1 h.2.2.1 h.2.2.2.1 _ _ h.2.2.2.2"),
     ("MEM_list_to_hypset_imp","exact fun l a h => hypMember l a _v0 h"),
     ("THM_sequent_ok_syn","exact fun h => sequentOk h"),
     ("TYPE","exact ⟨fun _ => varOk _ _,fun h => (Eq.mp appOK h).2⟩"),
     ("TERM","exact termParts _v0 _v1 _v2 _v3 _v4 _v5"),
     ("THM","exact theoremTerms _v0 _v1 _v2"),
     ("type_cmp_thm","exact ⟨funext fun x => funext (cmpType x),funext fun l => funext (cmpList l)⟩"),
     ("term_cmp_thm","exact funext fun x => funext (cmpTerm x)"),
     ("orda_eq_ORDA","exact ordaEq"),
     ("term_union_eq_TERM_UNION","exact unionEq"),
     ("term_remove_eq_TERM_REMOVE","exact removeEq"),
     ("aconv_thm","exact fun _ _ _ h => aconvEq h.2.1 h.2.2"),
     ("term_type","exact termTypeOk"),
     ("type_of_thm","exact typeOfOk _v0 _v1"),
     ("type_of_has_type","exact typeOfHasType _v0"),
     ("safe_mk_eq_thm","exact safeMkEqOk _v0 _v1 _v2 _v3 _v4 _v5"),
     ("vfree_in_eq","exact funext fun v => funext (freeInAll v)"),
     ("variant_eq","rfl"), ("frees_thm","exact fun _ => rfl")]

def internal := ["term_type_def_primitive"]

namespace Facts
set_option linter.all false in
set_option Elab.async false in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Proof.Table)
  let proofs := proofList p
  let skip := (complete.names.splitOn "\n").filter (fun n => !n.isEmpty && (proofs.lookup n).isNone)
  Statements.proveAll dependencies T libraryProofs
  Statements.proveAll extraLibrary T libraryProofs
  Statements.proveAll complete T proofs skip
  Statements.stateAll complete T (internal ++ proofs.map Prod.fst)
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  let K ← ofExcept ((← ofExcept Monadic.plan).symbols.table `Hol2Lean.Candle.Monadic.Table)
  let here ← getCurrNamespace
  Alignment.audit T [
    ⟨"holKernelProofLibrary", dependencies, here, []⟩,
    ⟨"holKernelExtraLibrary", extraLibrary, here, []⟩,
    ⟨"holKernelComplete", complete, here, internal⟩]
    (Mappings.generated p []) [S,K] (Mappings.inventory p)
end Facts

end Hol2Lean.Candle.Monadic.Proof
