import Hol2Lean.CakeML.ReferenceEvaluation

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def proofs : List (String × String) := [
  ("opapp_type_sound","rintro c m vs ts t ⟨ok,hop,args⟩
  obtain ⟨env,e,g,d,h,he,typed,run⟩ := opAppSound ok hop args
  exact ⟨env,e,g,d,h.globalOK,h.localOK,h.zero,he,typed,run⟩"),
  ("value_instantiation","rintro n args k c m v t h ⟨len,ok,free,_⟩
  exact valueSubst h len ok free"),
  ("expression_type_sound","rintro c s env es r s' g d ts n m ⟨run,hg,hd,ok,z,he,hs,values,typed⟩
  cases evaluateSound (d := d) (n := n) ok ⟨hg,hd,z⟩ hs he values typed
  case success f s'' vs ext out nt ne eq vals _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,vals⟩
  case raised f s'' v ext out nt ne eq hv _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,hv⟩
  case stopped f s'' a ext out nt ne fine eq _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,by cases a <;> first | trivial | exact (fine rfl).elim⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [callSoundness] do
    Statements.proveAll x T proofs

private def runtimeProofs : List (String × String) := [
  ("call_syntax","simp [All]"),
  ("call_type_op",compute),
  ("call_is_value","simp [All,isValue]"),
  ("call_type_letrec","intro g d fs e t
  apply propext
  exact ⟨fun h => by cases h with | letrec f b => exact ⟨_,f.functions,b⟩,
    fun ⟨_,f,b⟩ => .letrec (typedFunsIff.mpr f) b⟩"),
  ("build_rec_env_def",compute),
  ("dec_clock_def",compute),
  ("recordtype_type_env_seldef_v_fupd_def",compute),
  ("do_opapp_def","intro vs
  rcases vs with _ | ⟨v,_|⟨w,_|_⟩⟩ <;> first | rfl | cases v <;> try rfl
  rename_i env fs f
  simp only [listCase,valueCase,doOpApp,uncurry,cond,findRec,searchEq]
  split <;> split <;> first | contradiction | cases Lib.lookup fs f <;> rfl")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [callSyntax,callRuntime] do
    Statements.proveAll x T runtimeProofs

private def evaluationProofs : List (String × String) := [
  ("arithmetic_LESS_OR_EQ","simp [All,Nat.le_iff_lt_or_eq]"),
  ("call_clock_update",compute),
  ("expression_clock","intro s env es r t run
  have le := listClock s env es
  rw [run] at le
  exact le"),
  ("call_evaluate","intro s env es
  rw [single,evalApp]
  rcases h : evaluate s env es.reverse with ⟨mid,vs|err⟩ <;> try rfl
  simp only [dispatch,ite_true,pairCase,resultCase,cond]
  rcases doOpApp vs.reverse with _|⟨ρ,e⟩ <;> try rfl
  simp only [optionCase,pairCase]
  split <;> first | rfl | exact (single _ _ _).symm"),
  ("call_letrec","intro s env fs e
  rw [single,(unfoldClock s _ _).1,layer]
  simp only [← evalFixed,cond]
  split <;> split <;> first | contradiction | rfl | exact (single _ _ _).symm")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [callEvaluation] do
    Statements.proveAll x T evaluationProofs

end Hol2Lean.CakeML.Ref.Article.Facts
