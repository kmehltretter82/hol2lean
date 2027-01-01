import Hol2Lean.CakeML.ReferenceLibrary
import Hol2Lean.CakeML.ReferenceTyping
import Hol2Lean.CakeML.ReferenceEvaluation
import Hol2Lean.CakeML.ReferenceSound
import Hol2Lean.CakeML.CallProof
import Hol2Lean.CakeML.DataProof
import Hol2Lean.CakeML.CanonicalProof

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store

private def requirements : List Alignment.Rule := [
  .datatype (["Lit","Ident","Fun","Let","App","Letrec","Raise","Con","Log","If"].map ("HOL4.ast." ++ ·))
    ["ref_expr_distinct","ref_expr_injective","call_syntax","data_expr_distinct","data_expr_injective"],
  .datatype (["Andalso","Orelse"].map ("HOL4.ast." ++ ·)) ["data_lop_distinct"],
  Mappings.constructors "exp_or_val" ["HOL4.semanticPrimitives.Exp","HOL4.semanticPrimitives.Val"],
  .datatype (["Opref","Opderef","Opassign","Opapp"].map ("HOL4.ast." ++ ·)) ["ref_op_distinct","call_syntax"],
  Mappings.constructors "abort"
    (["Rtype_error","Rtimeout_error","Rffi_error"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "error_result" ["HOL4.semanticPrimitives.Rraise","HOL4.semanticPrimitives.Rabort"],
  Mappings.constructors "result" ["HOL4.semanticPrimitives.Rval","HOL4.semanticPrimitives.Rerr"],
  .specification "HOL4.arithmetic.-" ["arithmetic_SUB_0","arithmetic_SUB_MONO_EQ"],
  .specification "HOL4.typeSystem.type_e"
    ["ref_type_literals","ref_type_var","ref_type_let","ref_type_fun","ref_type_app","call_type_letrec",
     "data_type_raise","data_type_con","data_type_tuple","data_type_log","data_type_if"],
  .specification "HOL4.typeSystem.type_es" ["ref_type_es"],
  .specification "HOL4.typeSystem.type_op" ["ref_type_op","call_type_op"],
  .specification "HOL4.typeSystem.is_value" ["call_is_value","data_is_value"],
  .specification "HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.clock_fupd" ["call_clock_update"],
  .specification "HOL4.semanticPrimitives.do_app" ["ref_allocate","ref_read","ref_write","ref_bad_args"],
  .specification "HOL4.evaluate.evaluate"
    ["evaluate_nil","evaluate_cons","evaluate_sing","ref_evaluate_length","ref_evaluate_lit",
     "ref_evaluate_var","ref_evaluate_fun","ref_evaluate_let","ref_evaluate_app","call_evaluate","call_letrec",
     "data_evaluate_raise","data_evaluate_con","data_evaluate_log","data_evaluate_if"]] ++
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
