import Hol2Lean.CakeML.ReferenceLibrary
import Hol2Lean.CakeML.ReferenceTyping
import Hol2Lean.CakeML.ReferenceEvaluation
import Hol2Lean.CakeML.ReferenceSound
import Hol2Lean.CakeML.CallProof
import Hol2Lean.CakeML.OpenSound
import Hol2Lean.CakeML.PrimProof
import Hol2Lean.CakeML.CanonicalProof

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store

/-- HOL4 defines these operations by rounding real numbers. None of the
    exported statements depends on their values. -/
private def floatReason :=
  "HOL4 computes IEEE results. Lean uses an unspecified operation of the same type, so no IEEE law is claimed."

private def requirements : List Alignment.Rule := [
  .arbitrary "HOL4.bool.ARB" "HOL4 leaves the value open. Lib.arb selects an inhabitant.",
  .specification "HOL4.bnfPrelims.optSET" ["bnfPrelims_IN_optSET"],
  .datatype (["Lit","Ident","Fun","Let","App","Letrec","Raise","Con","Log","If",
      "Mat","Handle","Tannot","Lannot","Open","Assert"].map ("HOL4.ast." ++ ·))
    ["exp_11","exp_distinct","exp_induction"],
  .datatype (["W8","W64"].map ("HOL4.ast." ++ ·)) ["word_size_distinct","word_size_induction"],
  .datatype (["BoolT","IntT","CharT","StrT","WordT","Float64T"].map ("HOL4.ast." ++ ·))
    ["prim_type_11","prim_type_distinct","prim_type_induction"],
  .datatype (["AnyA","PrimA","ConsA","TupleA","ListA"].map ("HOL4.ast." ++ ·))
    ["shape_assert_11","shape_assert_distinct","shape_assert_induction"],
  .datatype (["Pany","Pvar","Plit","Pcon","Pref","Pas","Por","Ptannot"].map ("HOL4.ast." ++ ·))
    ["pat_11","pat_distinct","pat_induction"],
  .datatype (["Atvar","Atfun","Attup","Atapp"].map ("HOL4.ast." ++ ·))
    ["ast_t_11","ast_t_distinct","ast_t_induction"],
  .datatype (["NoLocs","Locs"].map ("HOL4.ast." ++ ·)) ["locs_11","locs_distinct","locs_induction"],
  Mappings.constructors "match_result"
    (["No_match","Match_type_error","Match"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "eq_result"
    (["Eq_val","Eq_type_error"].map ("HOL4.semanticPrimitives." ++ ·)),
  .datatype (["Andalso","Orelse"].map ("HOL4.ast." ++ ·)) ["data_lop_distinct"],
  Mappings.constructors "exp_or_val" ["HOL4.semanticPrimitives.Exp","HOL4.semanticPrimitives.Val"],
  .datatype (["Opref","Opderef","Opassign","Opapp","ListAppend",
      "VfromList","Vsub","Vlength","CopyVecVec",
      "Aalloc","AallocEmpty","Asub","Alength","Aupdate","CopyVecArr","CopyArrVec","CopyArrArr",
      "Implode","Explode","Strsub","Strlen","Strcat","CopyStrStr","StrScanEq","StrScanNeq",
      "Aw8alloc","Aw8sub","Aw8length","Aw8update","CopyAw8Aw8","Aw8ScanEq","Aw8ScanNeq",
      "ConfigGC","Equality","PtrEq",
      "Arith","FromTo","Test","PolyCompare","FFI",
      "Aw8subBit","Aw8updateBit","CopyStrAw8","CopyAw8Str"].map ("HOL4.ast." ++ ·))
    ["ref_op_distinct","call_syntax","ops_op_distinct","prim_op_injective","prim_op_distinct"],
  .datatype (["Lsl","Lsr","Asr","Ror"].map ("HOL4.ast." ++ ·)) ["shift_distinct","shift_induction"],
  .datatype (["RoundDown","TowardsZero"].map ("HOL4.ast." ++ ·)) ["div_round_distinct","div_round_induction"],
  .datatype (["Lt","Gt","Leq","Geq"].map ("HOL4.ast." ++ ·)) ["opb_distinct","opb_induction"],
  Mappings.constructors "arith" (["Add","Sub","Mul","Div","Mod","Neg","And","Xor","Or","Not",
    "Shift","Absolute","Sqrt","FMA"].map ("HOL4.ast." ++ ·)),
  .datatype (["Equal","Compare","AltCompare"].map ("HOL4.ast." ++ ·)) ["test_11","test_distinct","test_induction"],
  .datatype ["HOL4.sum.INL","HOL4.sum.INR"] ["sum_INR_INL_11","sum_sum_distinct","sum_sum_INDUCT"],
  .datatype ["HOL4.bool.the_value"] ["bool_ITSELF_UNIQUE"],
  .datatype (["roundTiesToEven","roundTowardPositive","roundTowardNegative","roundTowardZero"].map
    ("HOL4.binary_ieee." ++ ·)) ["rounding_distinct","rounding_induction"],
  Mappings.constructors "cmp_result" (["Cmp_val","Cmp_type_error"].map ("HOL4.semanticPrimitives." ++ ·)),
  .datatype (["FFI_diverged","FFI_failed"].map ("HOL4.ffi." ++ ·)) ["ffi_outcome_distinct","ffi_outcome_induction"],
  .datatype (["MappedRead","MappedWrite"].map ("HOL4.ffi." ++ ·)) ["shmem_op_distinct","shmem_op_induction"],
  .datatype (["ExtCall","SharedMem"].map ("HOL4.ffi." ++ ·)) ["ffiname_11","ffiname_distinct","ffiname_induction"],
  Mappings.constructors "oracle_result" (["Oracle_return","Oracle_final"].map ("HOL4.ffi." ++ ·)),
  Mappings.constructors "ffi_result" (["FFI_return","FFI_final"].map ("HOL4.ffi." ++ ·)),
  .datatype ["HOL4.ffi.IO_event"] ["io_event_11","io_event_induction"],
  .datatype ["HOL4.ffi.Final_event"] ["final_event_11","final_event_induction"],
  .specification "HOL4.arithmetic.DIV" ["arithmetic_DIVISION","arithmetic_DIV_0"],
  .specification "HOL4.arithmetic.MOD" ["arithmetic_DIVISION","arithmetic_MOD_0"],
  .specification "HOL4.integer.int_mul" ["integer_INT_MUL_CALCULATE"],
  .specification "HOL4.integer.int_div" ["integer_int_div"],
  .specification "HOL4.integer.int_mod" ["integer_int_mod"],
  .specification "HOL4.integer.int_quot" ["integer_int_quot"],
  .specification "HOL4.integer.int_rem" ["integer_int_rem"],
  .specification "HOL4.pred_set.CARD" ["pred_set_CARD_DEF"],
  .specification "HOL4.fcp.dimindex" ["fcp_dimindex_def","fcp_index_one","fcp_index_bit0"],
  .specification "HOL4.fcp.fcp_index" ["fcp_CART_EQ","fcp_FCP_BETA"],
  .specification "HOL4.fcp.FCP" ["fcp_FCP_BETA"],
  Mappings.constructors "abort"
    (["Rtype_error","Rtimeout_error","Rffi_error"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "error_result" ["HOL4.semanticPrimitives.Rraise","HOL4.semanticPrimitives.Rabort"],
  Mappings.constructors "result" ["HOL4.semanticPrimitives.Rval","HOL4.semanticPrimitives.Rerr"],
  .specification "HOL4.arithmetic.-" ["arithmetic_SUB_0","arithmetic_SUB_MONO_EQ"],
  .specification "HOL4.integer.int_of_num" ["integer_int_cases","integer_INT_INJ","integer_int_eq_calculate"],
  .specification "HOL4.integer.int_neg" ["integer_int_cases","integer_int_eq_calculate","integer_INT_LT_CALCULATE","integer_INT_ADD_CALCULATE"],
  .specification "HOL4.integer.int_lt" ["integer_INT_LT_CALCULATE"],
  .specification "HOL4.integer.int_add" ["integer_INT_ADD_CALCULATE"],
  .specification "HOL4.mlstring.strlen" ["mlstring_LENGTH_explode"],
  .specification "HOL4.typeSystem.type_e" ["type_e_rules","type_e_ind","type_e_cases"],
  .specification "HOL4.typeSystem.type_p" ["type_p_rules","type_p_ind","type_p_cases"],
  .specification "HOL4.typeSystem.type_ps" ["type_p_rules","type_p_ind","type_p_cases"],
  .specification "HOL4.typeSystem.type_es" ["type_e_rules","type_e_ind","type_e_cases"],
  .specification "HOL4.typeSystem.type_op" ["ref_type_op","call_type_op","ops_type_op","prim_type_op"],
  .specification "HOL4.typeSystem.is_value" ["is_value_def"],
  .specification "HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.clock_fupd" ["call_clock_update"],
  .specification "HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.ptr_eq_oracle" ["ops_state_ptreq"],
  .specification "HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.ptr_eq_oracle_fupd" ["ops_state_ptreq"],
  .specification "HOL4.semanticPrimitives.do_app"
    ["ref_allocate","ref_read","ref_write","ref_bad_args",
     "ops_do_app_misc","ops_do_app_vec","ops_do_app_arr","ops_do_app_str","ops_do_app_w8",
     "prim_do_app","prim_do_app_bytes"],
  .specification "HOL4.evaluate.evaluate"
    ["evaluate_nil","evaluate_cons","evaluate_sing","ref_evaluate_length","ref_evaluate_lit",
     "ref_evaluate_var","ref_evaluate_fun","ref_evaluate_let","ref_evaluate_app","call_evaluate","call_letrec",
     "data_evaluate_raise","data_evaluate_con","data_evaluate_log","data_evaluate_if",
     "match_evaluate_mat","match_evaluate_handle","match_evaluate_annotation",
     "open_evaluate_open","open_evaluate_assert","ops_evaluate_ptreq","ops_evaluate_app","prim_evaluate_app"],
  .specification "HOL4.evaluate.evaluate_match" ["match_rows_nil","match_rows_cons"]] ++
  (["refs","ffi","refs_fupd","ffi_fupd","next_type_stamp","next_exn_stamp","clock"].map fun f =>
    .specification ("HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\." ++ f) ["ref_state_updates"]) ++
  (["oracle","ffi_state","io_events"].map fun f =>
    .specification ("HOL4.ffi.recordtype\\.ffi_state\\.seldef\\." ++ f) ["prim_ffi_updates","prim_ffi_equal"]) ++
  (["ffi_state_fupd","io_events_fupd"].map fun f =>
    .specification ("HOL4.ffi.recordtype\\.ffi_state\\.seldef\\." ++ f) ["prim_ffi_updates"]) ++
  (["abs","add","div","equal","greaterEqual","greaterThan","isNan","lessEqual","lessThan","mul",
      "mul_add","negate","sqrt","sub"].map fun f =>
    .arbitrary ("HOL4.machine_ieee.fp64_" ++ f) floatReason)

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept checkedTable)
    (articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Ref.Article.Facts,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable, ← ofExcept Operations.checkedTable,
      ← ofExcept Environment.checkedTable, ← ofExcept Source.checkedTable, ← ofExcept Forms.checkedTable]
    (project := ``staticModel) (instances := [(``Expressions, ``expressions)])

end Hol2Lean.CakeML.Ref.Article
