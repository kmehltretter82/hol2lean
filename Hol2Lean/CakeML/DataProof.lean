import Hol2Lean.CakeML.ReferenceEvaluation

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

theorem alistUpdates : ∀ xs : List (A × B), fupdateList fempty xs.reverse = alistToFmap xs
  | [] => rfl
  | x::xs => by
    rw [List.reverse_cons,fupdateList,List.foldl_append]
    exact congrArg (fupdate · x) (alistUpdates xs)

/-- Value and expression typing write the same substitution in two ways. -/
theorem specializeAlist (names : List MLString) (args fields : List Ty) :
    specialize names args fields = fields.map (substType (alistToFmap (names.zip args))) := by
  rw [specialize,alistUpdates]

private def proofs : List (String × String) := [
  ("data_expr_injective","simp [All]"), ("data_expr_distinct","simp [All]"),
  ("data_lop_distinct","simp"), ("data_is_value","simp [All,isValue,every]"),
  ("data_type_raise","intro g d e t
  apply propext
  exact ⟨fun h => by cases h with | raise free e => exact ⟨free,e⟩,fun ⟨free,e⟩ => .raise free e⟩"),
  ("data_type_con","intro g d k es t
  apply propext
  constructor
  · intro h
    cases h with
    | con free len es entry =>
      rw [specializeAlist] at es
      exact ⟨_,_,_,_,rfl,free,len,es,entry⟩
  · rintro ⟨_,_,_,_,rfl,free,len,es,entry⟩
    exact .con free len (specializeAlist _ _ _ ▸ es) entry"),
  ("data_type_tuple","intro g d es t
  apply propext
  exact ⟨fun h => by cases h with | tuple es => exact ⟨_,rfl,es⟩,fun ⟨_,e,es⟩ => e ▸ .tuple es⟩"),
  ("data_type_log","intro g d f a b t
  apply propext
  exact ⟨fun h => by cases h with | log a b => exact ⟨rfl,a,b⟩,fun ⟨e,a,b⟩ => e ▸ .log a b⟩"),
  ("data_type_if","intro g d a b c t
  apply propext
  exact ⟨fun h => by cases h with | ifE a b c => exact ⟨a,b,c⟩,fun ⟨a,b,c⟩ => .ifE a b c⟩"),
  ("Boolv_def","intro b
  rfl"),
  ("do_con_check_def","intro e k n
  cases k with
  | none => rfl
  | some k =>
    simp only [conCheck,resolveEq,optionCase]
    cases nsLookup e k <;> rfl"),
  ("build_conv_def","intro e k vs
  cases k with
  | none => rfl
  | some k =>
    simp only [buildConv,resolveEq,optionCase]
    cases nsLookup e k <;> rfl"),
  ("do_log_def","exact fun op v e => doLogEq op v e"),
  ("do_if_def","exact fun v a b => doIfEq v a b"),
  ("data_evaluate_raise","intro s env e
  rw [single,evalRaise,single]
  rcases evalOne e s env with ⟨t,v|err⟩ <;> rfl"),
  ("data_evaluate_con","intro s env k es
  rw [single,evalCon]
  by_cases h : conCheck env.c k es.length <;> simp only [h,cond,ite_true,ite_false]
  · rcases evaluate s env es.reverse with ⟨t,vs|err⟩ <;> try rfl
    simp only [andThen,pairCase,resultCase]
    cases buildConv env.c k vs.reverse <;> rfl
  · rfl"),
  ("data_evaluate_log","intro s env op a b
  rw [single,evalLog,single]
  rcases evalOne a s env with ⟨t,v|err⟩ <;> try rfl
  simp only [andThen,pairCase,resultCase,listResult,hd,doLog]
  rcases asBool v with _|x <;> try rfl
  cases op <;> cases x <;> first | rfl | exact (single _ _ _).symm"),
  ("data_evaluate_if","intro s env a b c
  rw [single,evalIf,single]
  rcases evalOne a s env with ⟨t,v|err⟩ <;> try rfl
  simp only [andThen,pairCase,resultCase,listResult,hd,doIf]
  rcases asBool v with _|_|_ <;> first | rfl | exact (single _ _ _).symm")] ++
  Datatype.proofs ⟨"exp_or_val","Branch","branchCase",2⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [dataSyntax,dataTyping,dataRuntime,dataEvaluation] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
