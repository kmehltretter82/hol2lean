import Hol2Lean.Candle.Monadic.Proof.Contracts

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

/-- No operation other than type instantiation raises Clash. -/
def quietProofs : List (String × String) := [
  ("REFL_not_clash","exact quietREFL _ _"),
  ("TRANS_not_clash","exact quietTRANS _ _ _"),
  ("SYM_not_clash","exact quietSYM _ _"),
  ("ASSUME_not_clash","exact quietASSUME"),
  ("BETA_not_clash","exact quietBETA _ _"),
  ("ABS_not_clash","exact quietABS _ _ _"),
  ("EQ_MP_not_clash","exact quietEQMP _ _ _"),
  ("PROVE_HYP_not_clash","exact quietPROVE _ _ _"),
  ("DEDUCT_ANTISYM_RULE_not_clash","exact quietDEDUCT _ _ _"),
  ("MK_COMB_not_clash","exact quietMKCOMB _ _ _"),
  ("ALPHA_THM_not_clash","exact fun p l c => quietALPHA l c p"),
  ("INST_not_clash","exact quietINST _ _ _"),
  ("vsubst_not_clash","exact quietSubst _ _ _"),
  ("add_type_not_clash","exact quietAddType _ _ _"),
  ("add_constants_not_clash","exact quietAddConstants _ _"),
  ("add_def_not_clash","exact quietAddDef _ _"),
  ("get_const_type_not_clash","exact quietConstType _ _"),
  ("dest_var_not_clash","exact quietDestVar _ _"),
  ("dest_type_not_clash","exact quietDestType _ _"),
  ("dest_comb_not_clash","exact quietDestComb _ _"),
  ("dest_abs_not_clash","exact quietDestAbs _ _"),
  ("dest_eq_not_clash","exact quietDestEq _ _"),
  ("mk_abs_not_clash","exact quietMkAbs _ _ _"),
  ("mk_comb_not_clash","exact quietMkComb _ _ _"),
  ("mk_const_not_clash","exact quietMkConst _ _ _"),
  ("mk_eq_not_clash","exact quietMkEq _ _ _"),
  ("mk_type_not_clash","exact fun p => quietMkType p.1 p.2"),
  ("safe_mk_eq_not_clash","exact quietSafeEq _ _ _"),
  ("new_type_not_clash","exact quietNewType _ _ _"),
  ("new_constant_not_clash","exact quietNewConstant _ _ _"),
  ("new_axiom_not_clash","exact quietNewAxiom _ _"),
  ("new_specification_not_clash","exact quietSpecification _ _"),
  ("new_basic_definition_not_clash","exact quietBasicDefinition _ _"),
  ("new_basic_type_definition_not_clash","exact quietTypeDefinition _ _ _ _ _"),
  ("assoc_not_clash","exact fun k l s => quietAssoc k l s"),
  ("type_of_not_clash","exact fun t s => quietTypeOf t s"),
  ("map_not_clash_thm","exact fun f l s h => quietMap h l s"),
  ("forall_clash_thm","exact fun f l s h => quietAll h l s"),
  ("image_clash_thm","exact fun f l s h => quietImage h l s")]

/-- Destructors, constructors, lookups and syntax. -/
def basicProofs : List (String × String) := [
  ("ALOOKUP_ALL_DISTINCT_MEM_EXISTS","exact fun h => h.1.elim fun x m => ⟨x,distinctLookup h.2 m⟩"),
  ("MEM_frees","exact fun _ _ h => freesType h.1 h.2"),
  ("MEM_freesl","exact fun l x h => freeslType l h.1 x h.2"),
  ("MEM_term_list_subtract","exact fun l r x => by
    rw [Monadic.Facts.term_list_subtract_thm]; exact propext inFilter"),
  ("VARIANT'_thm","exact fun _ _ h => variantTerm h.2.1"),
  ("assoc_thm","exact fun _ _ _ _ _ h => assocFacts h"),
  ("concl_thm","exact fun h => h.2.2 ▸ conclPart h.1"),
  ("hyp_thm","exact fun h => h.2.2 ▸ hypParts h.1"),
  ("dest_thm_thm","exact fun h => by have k := theoremParts h.1; rw [h.2.2] at k; exact k"),
  ("dest_var_thm","exact fun h e => let k := destVarYields h.1 _ _ e; ⟨k.1,fun a b z => (k.2 (a,b) z).2⟩"),
  ("dest_const_thm","exact fun h e =>
    let k := destConstYields (standardSig h.2.2.1) h.1 _ _ e; ⟨k.1,fun a b z => k.2 (a,b) z⟩"),
  ("dest_comb_thm","exact fun e h => let k := destCombYields h.1 _ _ e; ⟨k.1,fun a b z => (k.2 (a,b) z).2⟩"),
  ("dest_abs_thm","exact fun h e => let k := destAbsYields h.1 _ _ e; ⟨k.1,fun a b z => k.2 (a,b) z⟩"),
  ("dest_eq_thm","exact fun h =>
    let k := destEqYields (standardSig h.2.2.2.1) h.2.1 _ _ h.1; ⟨k.1,fun a b z => k.2 (a,b) z⟩"),
  ("dest_type_thm","exact fun _ _ _ _ h => destTypeYields h.2.2 _ _ h.2.1"),
  ("dest_vartype_thm","exact fun _ _ _ _ h => destVartypeYields _ _ h"),
  ("rand_thm","exact fun h e => randYields h.1 _ _ e"),
  ("rator_thm","exact fun h e => ratorYields h.1 _ _ e"),
  ("is_term_thm","cases _v0 <;> simp [h_is_var, h_is_const, h_is_abs, h_is_comb, Synth.h_term_CASE]"),
  ("is_type_thm","exact fun a => by cases a <;> simp [h_is_type, Synth.h_type_CASE]"),
  ("is_vartype_thm","exact fun a => by cases a <;> simp [h_is_vartype, Synth.h_type_CASE]"),
  ("mk_abs_thm","exact fun _ h => mkAbsYields h.2.1 h.2.2 _ _ h.1"),
  ("mk_comb_thm","exact fun h => mkCombFacts h.1 h.2.1 h.2.2.1 h.2.2.2"),
  ("mk_const_thm","exact fun _ _ _ _ _ h => mkConstYields h.2.1 h.2.2 _ _ h.1"),
  ("mk_eq_thm","exact fun e h => mkEqFacts e h.1 h.2.1 h.2.2"),
  ("mk_fun_ty_thm","exact fun a b h => ⟨h.2.2.symm,h.2.2 ▸ arrowOK (standardSig h.1)
    (h.2.1 a List.mem_cons_self) (h.2.1 b (.tail _ List.mem_cons_self))⟩"),
  ("mk_type_thm","exact fun _ _ _ _ _ h => mkTypeFacts h.1 h.2.1 h.2.2"),
  ("mk_var_thm","exact fun h => h.2"), ("mk_vartype_thm","exact fun _ _ _ => varOk _ _"),
  ("rev_assocd_term_thm","exact funext fun x => funext fun i => funext fun d => revTerm x i d"),
  ("rev_assocd_type_thm","exact funext fun x => funext fun i => funext fun d => revType x i d"),
  ("the_axioms_THM","exact axiomsValid"), ("the_term_constants_TYPE","exact constantTypes"),
  ("type_subst","exact fun i a => ⟨typeSubstEq i a,fun h => (typeSubstEq i a).symm ▸ substType h.1 a h.2⟩"),
  ("tyvars_EQ_thm","exact funext tyvarsEq"),
  ("LIST_REL_MAP_EQ","exact fun l k h => listRelMap _ l k h"),
  ("ALL_DISTINCT_DISJOINT","exact fun _ _ h => appendDisjoint h"),
  ("hypset_ok_list_to_hypset","exact hypsetKeeps"),
  ("TYPE_CONS_EXTEND","exact fun h => typeSuffix (d := [_v0]) h.1 h.2"),
  ("TERM_CONS_EXTEND","exact fun h => termSuffix (d := [_v0]) h.1 h.2"),
  ("TYPE_APPEND_EXTEND","exact fun h => typeSuffix h.1 h.2"),
  ("TERM_APPEND_EXTEND","exact fun h => termSuffix h.1 h.2")]

/-- Substitution, type instantiation and the six theory updates. -/
def updateProofs : List (String × String) := [
  ("vsubst_thm","exact fun h => substCorrect h.1 h.2.1 h.2.2.1 _ _ h.2.2.2"),
  ("INST_thm","exact fun h => instCorrect h.2.1 h.2.2.1 h.2.2.2 _ _ h.1"),
  ("inst_aux_Var","exact rootVar _ _ _ _"),
  ("inst_aux_thm","exact fun _ _ _ _ _ _ h => instAuxFacts h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2"),
  ("inst_thm","exact fun h =>
    let k := (instRun h.1 h.2.1 h.2.2.1).symm.trans h.2.2.2
    ⟨(congrArg Prod.snd k).symm,(congrArg Prod.fst k).symm,
      instTerm (standardSig h.2.2.1.2.1) h.1 h.2.1⟩"),
  ("INST_TYPE_thm","exact fun h => instTypeCorrect h.1 h.2.1 h.2.2.1 h.2.2.2"),
  ("new_type_thm","exact fun h => (newTypeGrows h _ _).unit h"),
  ("new_constant_thm","exact fun h => (newConstantGrows h.1 h.2 _).unit h.1"),
  ("new_axiom_thm","exact fun h => ((newAxiomGrows h.1 h.2).mono fun _ _ => And.left).contract h.1"),
  ("new_specification_thm","exact fun h => ((specificationGrows h.1 h.2).mono fun _ _ => And.left).contract h.2"),
  ("new_basic_definition_thm","exact fun h => ((basicDefinitionGrows h.1 h.2).mono fun _ _ => And.left).contract h.2"),
  ("new_basic_type_definition_thm","exact fun h => ((typeDefinitionGrows h.1 h.2 _ _ _).mono fun _ _ => And.left).both h.2")]

def proofList (p : Definitions.Plan) :=
  (p.defs.map fun d => (d.fact,d.proof)) ++ basicProofs ++ quietProofs ++ updateProofs ++ inductionGroup ["term_type"] "h_my_term_size x" 1 ++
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
