import Hol2Lean.CakeML.ReferenceLibrary
import Hol2Lean.CakeML.ReferenceTyping
import Hol2Lean.CakeML.ReferenceEvaluation
import Hol2Lean.CakeML.ReferenceSound
import Hol2Lean.CakeML.CallProof
import Hol2Lean.CakeML.OpenSound
import Hol2Lean.CakeML.CanonicalProof

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store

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
  .datatype (["Andalso","Orelse"].map ("HOL4.ast." ++ ·)) ["data_lop_distinct"],
  Mappings.constructors "exp_or_val" ["HOL4.semanticPrimitives.Exp","HOL4.semanticPrimitives.Val"],
  .datatype (["Opref","Opderef","Opassign","Opapp"].map ("HOL4.ast." ++ ·)) ["ref_op_distinct","call_syntax"],
  Mappings.constructors "abort"
    (["Rtype_error","Rtimeout_error","Rffi_error"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "error_result" ["HOL4.semanticPrimitives.Rraise","HOL4.semanticPrimitives.Rabort"],
  Mappings.constructors "result" ["HOL4.semanticPrimitives.Rval","HOL4.semanticPrimitives.Rerr"],
  .specification "HOL4.arithmetic.-" ["arithmetic_SUB_0","arithmetic_SUB_MONO_EQ"],
  .specification "HOL4.typeSystem.type_e" ["type_e_rules","type_e_ind","type_e_cases"],
  .specification "HOL4.typeSystem.type_p" ["type_p_rules","type_p_ind","type_p_cases"],
  .specification "HOL4.typeSystem.type_ps" ["type_p_rules","type_p_ind","type_p_cases"],
  .specification "HOL4.typeSystem.type_es" ["type_e_rules","type_e_ind","type_e_cases"],
  .specification "HOL4.typeSystem.type_op" ["ref_type_op","call_type_op"],
  .specification "HOL4.typeSystem.is_value" ["is_value_def"],
  .specification "HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.clock_fupd" ["call_clock_update"],
  .specification "HOL4.semanticPrimitives.do_app" ["ref_allocate","ref_read","ref_write","ref_bad_args"],
  .specification "HOL4.evaluate.evaluate"
    ["evaluate_nil","evaluate_cons","evaluate_sing","ref_evaluate_length","ref_evaluate_lit",
     "ref_evaluate_var","ref_evaluate_fun","ref_evaluate_let","ref_evaluate_app","call_evaluate","call_letrec",
     "data_evaluate_raise","data_evaluate_con","data_evaluate_log","data_evaluate_if",
     "match_evaluate_mat","match_evaluate_handle","match_evaluate_annotation",
     "open_evaluate_open","open_evaluate_assert"],
  .specification "HOL4.evaluate.evaluate_match" ["match_rows_nil","match_rows_cons"]] ++
  (["refs","ffi","refs_fupd","ffi_fupd","next_type_stamp","next_exn_stamp","clock"].map fun f =>
    .specification ("HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\." ++ f) ["ref_state_updates"])

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept checkedTable)
    (articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Ref.Article.Facts,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable, ← ofExcept Operations.checkedTable,
      ← ofExcept Environment.checkedTable, ← ofExcept Source.checkedTable, ← ofExcept Forms.checkedTable]
    (project := ``staticModel) (instances := [(``Expressions, ``expressions)])

end Hol2Lean.CakeML.Ref.Article
