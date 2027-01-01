import Hol2Lean.Candle.Semantics.Source
import Hol2Lean.Candle.Semantics.Rules

/- HOL4's statements about the semantics, proved for the definitions in this
   directory. The statements come from the exported articles, so a definition
   that differs from HOL4's fails here. -/
namespace Hol2Lean.Candle.Semantics
open Lean Faithful Standard Lib
open Synth (H_type H_term H_update)

theorem selected (P : α → Prop) : comprehension (fun a => (a,P a)) = P := funext fun x => propext
  ⟨fun ⟨y,h⟩ => by obtain ⟨rfl,k⟩ := Prod.mk.inj h; exact k ▸ trivial,fun h => ⟨x,congrArg (x,·) (eq_true h).symm⟩⟩

theorem uniqueWitness {p : α → Prop} : (∃ b, p b ∧ ∀ c, p c → c = b) ↔ existsUnique p :=
  ⟨fun ⟨b,h,k⟩ => ⟨⟨b,h⟩,fun x y m => (k x m.1).trans (k y m.2).symm⟩,fun ⟨⟨b,h⟩,k⟩ => ⟨b,h,fun c m => k c b ⟨m,h⟩⟩⟩

theorem memBigcross {U : Type u} [Nonempty U] {mem : U → U → Prop} (st : IsSetTheory mem) : ∀ {l : List U} {x : U},
    mem x (bigcross mem l) ↔ ∃ xs, x = tuple mem xs ∧ Monadic.Proof.listRel mem xs l
  | [], x => (memOne st).trans ⟨fun h => ⟨[],h,trivial⟩,fun ⟨xs,h,r⟩ => match xs, r with | [], _ => h⟩
  | a::l, x => by
    refine (memProduct st).trans ⟨?_,?_⟩
    · rintro ⟨b,c,hb,hc,rfl⟩
      obtain ⟨xs,rfl,r⟩ := (memBigcross st).mp hc
      exact ⟨b::xs,rfl,hb,r⟩
    · rintro ⟨xs,rfl,r⟩
      match xs, r with
      | b::xs, r => exact ⟨b,tuple mem xs,r.1,(memBigcross st).mpr ⟨xs,rfl,r.2⟩,rfl⟩

def libraryFacts : List (String × String) := [
  ("bool_EXISTS_UNIQUE_DEF","rfl"),
  ("finite_map_FEVERY_ALL_FLOOKUP","exact fun p m => propext ⟨fun h a b k => h a b ((flookup_eq m a b).mp k),
    fun h a b k => h a b ((flookup_eq m a b).mpr k)⟩"),
  ("list_HD","exact fun _ _ => rfl"),
  ("combin_UPDATE_def","exact fun _ _ => rfl")]

def setDefinitions : List (String × String) :=
  (["upair_def","union_def","sub_def","power_def","two_def","true_def","false_def","one_def","empty_def"].map
    fun n => (n,"exact fun _ => rfl")) ++ [
  ("unit_def","exact fun _ _ => rfl"), ("boolean_def","exact fun _ _ => rfl"),
  ("pair_def","exact fun _ _ _ => rfl"), ("relspace_def","exact fun _ _ _ => rfl"),
  ("product_def","exact fun _ _ _ => rfl"), ("binary_union_def","exact fun _ _ _ => rfl"),
  ("holds_def","exact fun _ _ _ => rfl"), ("apply_def","exact fun _ _ _ => rfl"),
  ("abstract_def","exact fun _ _ _ _ => rfl"), ("is_set_theory_def","exact fun _ => rfl"),
  ("is_model_def","exact fun _ _ _ => rfl"), ("is_choice_def","exact fun _ _ => rfl"),
  ("tuple_def","exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩"),
  ("bigcross_def","exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩"),
  ("extensional_def","exact fun _ => propext ⟨
    fun h x y => propext ((h x y).trans ⟨fun k a => propext (k a),fun k a => iff_of_eq (k a)⟩),
    fun h x y => (iff_of_eq (h x y)).trans ⟨fun k a => iff_of_eq (k a),fun k a => propext (k a)⟩⟩"),
  ("is_separation_def","exact fun _ _ => propext
    ⟨fun h x P a => propext (h x P a),fun h x P a => iff_of_eq (h x P a)⟩"),
  ("is_power_def","exact fun _ _ => propext ⟨fun h x a => propext (h x a),fun h x a => iff_of_eq (h x a)⟩"),
  ("is_union_def","exact fun _ _ => propext ⟨fun h x a => propext (h x a),fun h x a => iff_of_eq (h x a)⟩"),
  ("is_upair_def","exact fun _ _ => propext ⟨fun h x y a => propext (h x y a),fun h x y a => iff_of_eq (h x y a)⟩"),
  ("is_infinite_def","exact fun _ _ => congrArg (fun p => ¬finite p) (selected _).symm"),
  ("funspace_def","exact fun mem s t => congrArg (separate mem (relspace mem s t)) (funext fun f =>
    propext (forall_congr' fun a => imp_congr_right fun _ => uniqueWitness))")]

def setFacts : List (String × String) := [
  ("upair_unique","exact fun e _ _ h => upairUnique e h.1 h.2"),
  ("union_unique","exact fun e _ _ h => unionUnique e h.1 h.2"),
  ("separation_unique","exact fun e _ _ h => separationUnique e h.1 h.2"),
  ("power_unique","exact fun e _ _ h => powerUnique e h.1 h.2"),
  ("upair_inj","exact fun st _ _ _ _ => propext (upairInj st)"),
  ("unit_inj","exact fun st _ _ => propext ⟨unitInj st,fun h => h ▸ rfl⟩"),
  ("unit_eq_upair","exact fun st _ _ _ => propext (unitUpair st)"),
  ("pair_inj","exact fun st _ _ _ _ => propext ⟨pairInj st,fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩"),
  ("tuple_inj","exact fun st _ _ => propext (tupleInj st)"),
  ("tuple_empty","exact fun st _ => propext (tupleEmpty st)"),
  ("pair_not_empty","exact fun st => pairNotEmpty st"),
  ("true_neq_false","exact fun st => trueNeFalse st"),
  ("mem_upair","exact fun st _ _ _ => propext (memUpair st)"),
  ("mem_unit","exact fun st _ _ => propext (memUnit st)"),
  ("mem_union","exact fun st _ _ => propext (memUnions st)"),
  ("mem_two","exact fun st _ => propext (memUpair st)"),
  ("mem_sub","exact fun st _ _ _ => propext (memSep st)"),
  ("mem_power","exact fun st _ _ => propext (memPower st)"),
  ("mem_one","exact fun st _ => propext (memOne st)"),
  ("mem_empty","exact fun st _ => memEmpty st"),
  ("mem_boolset","exact fun st _ => propext (memBoolset st)"),
  ("mem_binary_union","exact fun st _ _ _ => propext (memBinaryUnion st)"),
  ("mem_bigcross","exact fun st _ _ => propext (memBigcross st)"),
  ("mem_product","exact fun st _ _ _ => propext ((memProduct st).trans
    (exists_congr fun _ => exists_congr fun _ => ⟨fun ⟨h,k,e⟩ => ⟨e,h,k⟩,fun ⟨e,h,k⟩ => ⟨h,k,e⟩⟩))"),
  ("is_upair_upair","exact fun st _ _ _ => memUpair st"),
  ("is_union_union","exact fun st _ _ => memUnions st"),
  ("is_separation_sub","exact fun st _ _ _ => memSep st"),
  ("is_power_power","exact fun st _ _ => memPower st"),
  ("is_model_is_set_theory","exact fun h => h.1"),
  ("is_extensional","exact fun h => h.1"),
  ("indset_inhabited","exact fun h => Classical.byContradiction fun n => h ⟨[],fun x hx => absurd ⟨x,hx⟩ n⟩"),
  ("in_funspace_abstract","exact fun st f _ _ h => ⟨apply _v0 f,funspaceEta st h,fun _ k => applyMem st k h⟩"),
  ("funspace_inhabited","exact fun st _ _ h => funspaceInhabited st h.2"),
  ("boolean_in_boolset","exact fun st b => booleanMem st b"),
  ("boolean_eq_true","exact fun st _ => propext (booleanTrue st)"),
  ("apply_in_rng","exact fun st _ _ _ _ h => applyMem st h.1 h.2"),
  ("apply_abstract","exact fun st _ _ _ _ h => applyAbstract st h.1 h.2"),
  ("apply_abstract_matchable","exact fun _ _ _ _ _ h => (applyAbstract h.2.2.1 h.1 h.2.1).trans h.2.2.2"),
  ("abstract_in_funspace","exact fun st _ _ _ h => abstractMem st h"),
  ("abstract_in_funspace_matchable","exact fun st _ _ _ _ h => h.2 ▸ abstractMem st h.1"),
  ("abstract_eq","exact fun st _ _ _ _ _ h => abstractEq st h")]

theorem termInduct {U : Type u}
    {P : (U → U → Prop) → FMap MLString H_type → Interp U → Valuation U → H_term → Prop}
    (var : ∀ m s i v x a, P m s i v (.Var x a)) (const : ∀ m s i v x a, P m s i v (.Const x a))
    (comb : ∀ m s i v f x, P m s i v f ∧ P m s i v x → P m s i v (.Comb f x))
    (abs : ∀ m s i v x a b, (∀ u, P m s i (v.1,update (x,a) u v.2) b) → P m s i v (.Abs (.Var x a) b))
    (other : ∀ m s i v t b, (∀ x a, t ≠ H_term.Var x a) → P m s i v (.Abs t b)) :
    ∀ m s i v t, P m s i v t := by
  intro m s i v t
  induction t generalizing v with
  | Var x a => exact var ..
  | Const x a => exact const ..
  | Comb f x hf hx => exact comb _ _ _ _ _ _ ⟨hf v,hx v⟩
  | Abs t b _ hb =>
    cases t with
    | Var x a => exact abs _ _ _ _ _ _ _ fun u => hb _
    | _ => exact other _ _ _ _ _ _ nofun

/-- HOL4 states axiom_of_choice under a hypothesis outside the formula, which
    the statement format does not cover. choiceFunction proves the same. -/
def unsupported := ["axiom_of_choice"]

def semanticFacts : List (String × String) := [
  ("typesem_ind","exact fun _ h δ τ => Synth.type_induct (h.1 δ τ) (h.2 δ τ)"),
  ("typesem_def","exact ⟨fun _ _ _ => typesem.eq_1 ..,fun _ _ _ _ => typesemApp _ _ _ _⟩"),
  ("termsem_ind","exact fun _ h => termInduct h.1 h.2.1 h.2.2.1 h.2.2.2.1 fun m s i v t b no => by
    cases t with
    | Var x a => exact absurd rfl (no x a)
    | Const => exact h.2.2.2.2.1 ..
    | Comb => exact h.2.2.2.2.2.1 ..
    | Abs => exact h.2.2.2.2.2.2 .."),
  ("termsem_def","exact ⟨fun _ _ _ _ _ _ => termsem.eq_1 ..,fun _ _ _ _ _ _ => termsem.eq_2 ..,
    fun _ _ _ _ _ _ => termsem.eq_3 ..,fun _ _ _ _ _ _ _ => termsem.eq_4 ..⟩"),
  ("satisfies_def","exact fun _ _ _ _ _ => rfl"), ("models_def","exact fun _ _ _ => rfl"),
  ("is_valuation_def","exact fun _ _ _ _ => rfl"), ("is_type_valuation_def","exact fun _ _ => rfl"),
  ("is_type_assignment_def","exact fun _ _ _ => rfl"), ("is_term_valuation_def","exact fun _ _ _ _ _ => rfl"),
  ("is_term_assignment_def","exact fun _ _ _ _ => rfl"), ("is_structure_def","exact fun _ _ _ _ => rfl"),
  ("is_std_type_assignment_def","exact fun _ _ => rfl"), ("is_std_interpretation_def","exact fun _ _ => rfl"),
  ("is_interpretation_def","exact fun _ _ _ => rfl"), ("interprets_def","exact fun _ _ _ _ _ => rfl"),
  ("instance_def","exact fun _ _ _ _ _ _ h => h.2 ▸ funext fun τ => instanceEq h.1 τ"),
  ("entails_def","exact fun _ _ _ _ => rfl")]

def ruleFacts : List (String × String) := [
  ("proves_sound","exact fun st _ _ h => provesSound st h"),
  ("REFL_correct","exact fun st _ _ h => reflRule st h.1 h.2"),
  ("ASSUME_correct","exact fun _ _ h => assumeRule h.1 h.2.1 h.2.2"),
  ("BETA_correct","exact fun st _ _ _ _ h => betaRule st h.1 h.2.1 h.2.2"),
  ("ABS_correct","exact fun st _ _ _ _ _ _ h => absRule st h.1 h.2.1 h.2.2"),
  ("MK_COMB_correct","exact fun st _ _ _ _ _ _ _ h => combRule st h.1 h.2.1 h.2.2"),
  ("EQ_MP_correct","exact fun st _ _ _ _ _ _ h => eqMpRule st h.1 h.2.1 h.2.2"),
  ("DEDUCT_ANTISYM_correct","exact fun st _ _ _ _ _ h => deductRule st h.1 h.2"),
  ("INST_correct","exact fun st _ _ _ h => instRule st h.1 h.2"),
  ("INST_TYPE_correct","exact fun _ _ _ _ h => instTypeRule h.1 h.2"),
  ("binary_inference_rule","exact fun _ _ _ _ _ _ _ h => binaryRule h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2")]

def extensionFacts : List (String × String) :=
  let rules := "Synth.Syntax.updates_rules"
  [("equal_on_def","exact fun _ _ _ => rfl"), ("sound_update_def","exact fun _ _ _ => rfl"),
  ("new_constant_correct",s!"exact fun st _ _ _ h => updateSound st ({rules}.2.1 _ _ _ h.2) h.1 nofun"),
  ("new_specification_correct",s!"exact fun st _ _ _ h => updateSound st ({rules}.2.2.1 _ _ _ h.2) h.1 nofun"),
  ("new_type_correct",s!"exact fun st _ _ _ h => updateSound st ({rules}.2.2.2.1 _ _ _ h.2) h.1 nofun"),
  ("new_type_definition_correct",s!"exact fun st _ _ _ _ _ _ h =>
    updateSound st ({rules}.2.2.2.2 _ _ _ _ _ _ h) (Monadic.Proof.sequentTyped h.1).1 nofun"),
  ("updates_consistent","exact fun st _ _ step h => updateSound st step h.1 h.2"),
  ("extends_consistent","exact fun st _ _ ext _ h => extendsSound st h.1 h.2.1 ext h.2.2"),
  ("consistent_theory_def","exact fun _ => rfl"),
  ("proves_consistent","exact fun st _ h => h.2.elim fun _ m => modelConsistent st h.1 m"),
  ("init_ctxt_has_model","exact fun st => ⟨_,initialModel st⟩"),
  ("min_hol_consistent","exact fun st _ h =>
    let ⟨_,_,m⟩ := extendsSound st Monadic.Proof.initial (initialModel st) h.1 h.2
    modelConsistent st (extendsOk h.1 Monadic.Proof.initial) m")]

namespace Facts
set_option linter.all false in
set_option Elab.async false in
run_cmd do
  let T ← ofExcept ((← ofExcept symbols).table `Hol2Lean.Candle.Semantics.Table)
  Statements.proveAll library T libraryFacts
  Statements.proveAll setSpec T (setDefinitions ++ setFacts) unsupported
  Statements.proveAll holSemantics T semanticFacts
  Statements.proveAll soundness T ruleFacts
  for x in [models,extension,consistency] do Statements.proveAll x T extensionFacts
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  let K ← ofExcept ((← ofExcept Monadic.plan).symbols.table `Hol2Lean.Candle.Monadic.Table)
  let P ← ofExcept ((← ofExcept Monadic.Proof.plan).symbols.table `Hol2Lean.Candle.Monadic.Proof.Table)
  let here ← getCurrNamespace
  Alignment.audit T [
    ⟨"setSpec", setSpec, here, unsupported⟩, ⟨"holSemantics", holSemantics, here, []⟩,
    ⟨"holSoundness", soundness, here, []⟩, ⟨"holSemanticsModels", models, here, []⟩,
    ⟨"holExtension", extension, here, []⟩, ⟨"holConsistency", consistency, here, []⟩,
    ⟨"holSemanticsLibrary", library, here, []⟩]
    [.specification "HOL4.holSemantics.instance" ["instance_def"]] [S,K,P]
end Facts

end Hol2Lean.Candle.Semantics
