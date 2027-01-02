import Hol2Lean.CakeML.DeclarationProof
import Hol2Lean.CakeML.OperatorProof
import Hol2Lean.CakeML.ProgramProof
import Hol2Lean.CakeML.References

namespace Hol2Lean.CakeML.Ref.Article.Programs
open Candle Candle.Faithful Store

private def fields (record : String) (names laws : List String) : List Alignment.Rule :=
  names.map fun f => .specification ("HOL4.semanticPrimitives.recordtype\\." ++ record ++ "\\.seldef\\." ++ f) laws

private def requirements : List Alignment.Rule := [
  Mappings.constructors "dec" (["Dlet","Dletrec","Dtype","Dtabbrev","Dexn","Dmod","Dlocal","Denv","Dopen"].map
    ("HOL4.ast." ++ ·)),
  Mappings.constructors "thunk_op" (["AllocThunk","UpdateThunk","ForceThunk"].map ("HOL4.ast." ++ ·)),
  Mappings.constructors "op" (["Strsub_unsafe","Vsub_unsafe","Asub_unsafe","Aupdate_unsafe","Aw8sub_unsafe",
    "Aw8update_unsafe","Aw8subBit_unsafe","Aw8updateBit_unsafe","XorAw8Str_unsafe","AallocFixed","UnsafeIndexArith",
    "UnsafeIndexTest","ThunkOp","Eval","Env_id"].map ("HOL4.ast." ++ ·)),
  Mappings.constructors "dest_thunk_ret" (["BadRef","NotThunk","IsThunk"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "outcome" (["Success","Resource_limit_hit","FFI_outcome"].map ("HOL4.ffi." ++ ·)),
  Mappings.constructors "behaviour" (["Diverge","Terminate","Fail"].map ("HOL4.ffi." ++ ·)),
  -- Lazy lists are the final coalgebra: every way to produce elements gives exactly one list.
  .datatype ["HOL4.llist.LNIL","HOL4.llist.LCONS"]
    ["llist_LCONS_11","llist_LCONS_NOT_NIL","llist_llist_CASES","llist_llist_Axiom_1ue"],
  .specification "HOL4.ffi.recordtype\\.ffi_state\\.seldef\\.oracle_fupd" ["ffi_state_accfupds"],
  .specification "HOL4.llist.LTAKE" ["llist_LTAKE_THM"],
  .specification "HOL4.llist.toList" ["llist_toList_THM"],
  .specification "HOL4.finite_map.o_f" ["finite_map_FLOOKUP_o_f"],
  .specification "HOL4.typeSystem.type_d" ["type_d_rules","type_d_ind","type_d_cases"],
  .specification "HOL4.typeSystem.type_ds" ["type_d_rules","type_d_ind","type_d_cases"]] ++
  fields "state" ["eval_state","eval_oracle"] ["state_component_equality","state_accfupds"] ++
  fields "state" ["eval_state_fupd","eval_oracle_fupd","next_type_stamp_fupd","next_exn_stamp_fupd"] ["state_accfupds"] ++
  fields "source_eval_state" ["decode_decs","env_id_counter","init_ok","initialised","closure","history"]
    ["source_eval_state_component_equality","source_eval_state_accfupds"] ++
  fields "source_eval_state" ["decode_decs_fupd","env_id_counter_fupd","init_ok_fupd","initialised_fupd","closure_fupd",
    "history_fupd"] ["source_eval_state_accfupds"]

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept checkedTable)
    (articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Ref.Article.Programs.Facts,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable, ← ofExcept Operations.checkedTable,
      ← ofExcept Environment.checkedTable, ← ofExcept Source.checkedTable, ← ofExcept Forms.checkedTable,
      ← ofExcept Article.checkedTable]
    (project := ``staticModel) (instances := [(``Expressions, ``expressions)])

end Hol2Lean.CakeML.Ref.Article.Programs
