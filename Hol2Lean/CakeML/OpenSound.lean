import Hol2Lean.CakeML.OpenProof
import Hol2Lean.CakeML.MatchSound

/- Run-time, evaluation and soundness certificates for Open and Assert. -/
namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem arityEq (e : Names (Nat × Stamp)) (k : Name) : arity e k = conArity e k := by
  simp only [arity,conArity,resolveEq]
  cases nsLookup e k <;> rfl

theorem checkPrimBool (v : Val) : checkPrim (E := Expr) .bool v = (v = boolV True ∨ v = boolV False) := by
  apply propext
  have t := asBoolEq v true
  have f := asBoolEq v false
  simp only [ite_true,Bool.false_eq_true,ite_false] at t f
  simp only [checkPrim,boolV,Lib.cond,ite_true,ite_false,Option.isSome_iff_exists,← t,← f]
  exact ⟨fun ⟨b,hb⟩ => by cases b <;> simp [hb],fun h => h.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)⟩

private def openRuntimeProofs : List (String × String) := [
  ("recordtype_sem_env_seldef_c_fupd_def",compute),
  ("extend_dec_env_def",compute),
  ("open_dec_env_def","intro path env
  simp only [openEnv,openModuleEq]
  cases nsOpen path env.v <;> try rfl
  cases nsOpen path env.c <;> rfl"),
  ("v_to_list_def","refine ⟨?_,?_,?_⟩
  · intro tag
    rw [toList,iteCond]
    rfl
  · intro w v tag
    rw [toList,iteCond]
    cases toList w <;> rfl
  · repeat' apply And.intro
    all_goals simp only [All]; intros; rfl"),
  ("check_type_def","refine ⟨checkPrimBool _v0,?_⟩
  repeat' apply And.intro
  all_goals
    cases _v0 with
    | lit l => cases l <;> simp [checkPrim]
    | _ => simp [checkPrim]"),
  ("con_arity_def","intro e k
  unfold conArity
  rcases nsLookup e k with _|⟨a,b⟩ <;> rfl"),
  ("check_shape_def","refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [All,checkShape,shapeHolds]
  · simp [All,checkShape,shapeHolds]
  · intro v e k
    apply propext
    simp only [checkShape,shapeHolds,arityEq]
    cases pmatch e [] (.con (some k) (List.replicate (conArity e k) .any)) v [] <;> simp [Match.sane]
  · intro v ss e
    cases v <;> try simp [checkShape,shapeHolds,valueCase]
    rename_i o vs
    cases o <;> simp [checkShape,checkShapes,shapeHolds,valueCase,optionCase]
  · intro v s e
    simp only [checkShape,shapeHolds]
    cases toList v <;> simp [optionCase,every,checkShape]
  · simp [All,checkShape,checkShapes,shapesHold]")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [openRuntime] do
    Statements.proveAll x T openRuntimeProofs

private def openEvalProofs : List (String × String) := [
  ("open_evaluate_open","intro s env path e
  rw [single,evalOpen]
  cases openEnv path env with
  | none => rfl
  | some o => exact (single _ _ _).symm"),
  ("open_evaluate_assert","intro s env e sa
  rw [single,evalAssert,single]
  rcases evalOne e s env with ⟨t,v|err⟩ <;> try rfl
  simp only [andThen,pairCase,resultCase,listResult,hd]
  by_cases h : checkShape env.c sa v <;> simp only [h,cond,ite_true,ite_false] <;> rfl")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [openEvaluation] do
    Statements.proveAll x T openEvalProofs

private def openSoundProofs : List (String × String) := [
  ("shape_type_sound","constructor
  · rintro n g s t h e c m store v ⟨ok,bools,lists,he,_,hv⟩
    exact shapeSound ok bools lists he s t v h hv
  · rintro n g ss ts h e c m store vs ⟨ok,bools,lists,he,_,hv⟩
    exact shapesSound ok bools lists he ss ts vs h hv")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [openSoundness] do
    Statements.proveAll x T openSoundProofs

end Hol2Lean.CakeML.Ref.Article.Facts
