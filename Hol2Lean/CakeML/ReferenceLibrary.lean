import Hol2Lean.CakeML.ReferenceTable

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def datatypes : List Datatype := [
  ⟨"abort","Abort","abortCase",3⟩, ⟨"error_result","Err","errCase",2⟩,
  ⟨"result","Result","resultCase",2⟩]

private def proofs : List (String × String) := [
  ("result_11","simp [All,failure]"), ("result_distinct","simp [All,failure]"),
  ("result_nchotomy","intro x
  cases x <;> simp [failure]"),
  ("result_induction","intro P h x
  cases x <;> simp_all [All,Imp,failure]"),
  ("result_case_def",compute), ("recordtype_sem_env_seldef_v_fupd_def",compute),
  ("ref_allocate",compute),
  ("ref_read","intro s ffi b n
  simp only [doApp,doTyped]
  cases CakeML.lookup n s <;> first | rfl | cases ‹Cell Val› <;> rfl"),
  ("ref_write","intro s ffi b n v
  simp only [doApp,doTyped,writeRefEq]
  cases assign n (.ref v) s <;> rfl"),
  ("ref_state_updates",compute),
  ("ref_bad_args","repeat' apply And.intro
  all_goals
    intro s ffi vs h
    rcases vs with _ | ⟨v,_|⟨w,_|_⟩⟩ <;> first | rfl | cases v <;> simp_all [All,doApp,doTyped]
  all_goals exact False.elim (h _ Iff.rfl)")] ++
  (["bind_stamp_def","chr_stamp_def","div_stamp_def","subscript_stamp_def","bool_type_num_def",
    "list_type_num_def","ctMap_has_exns_def","ctMap_has_bools_def","ctMap_has_lists_def",
    "good_ctMap_def"].map fun n => (n,compute)) ++ datatypes.flatMap Datatype.proofs

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refResults, refConstructors, refPrimitives, refReject] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
