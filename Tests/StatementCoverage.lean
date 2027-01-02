import Tests.Statements
import Tests.CandleDefinitions
import Tests.CandleMonadic
import Hol2Lean.Candle.Semantics.Statement
import Tests.CakeMLStore
import Tests.CakeML
import Tests.CakeMLReferences
import Tests.CakeMLDeclarations

/- Run directly with Leap to assemble the cached audits. Check the partition
   of facts independently against the name files on disk. -/
namespace Hol2Lean.StatementCoverage
open Lean Elab Command

def models : List (String × Name) := [
  ("parmove", ``Parmove.Inputs.Library.Table.coverage),
  ("holSyntaxHandwritten", ``Candle.Faithful.Table.coverage),
  ("holSyntax", ``Candle.Synth.Table.coverage),
  ("holKernelLibrary", ``Candle.Monadic.Library.coverage),
  ("holKernel", ``Candle.Monadic.Table.coverage),
  ("holKernelProof", ``Candle.Monadic.Proof.Table.coverage),
  ("holSemantics", ``Candle.Semantics.Table.coverage),
  ("cakeMLStore", ``CakeML.Store.Table.coverage),
  ("cakeMLOperations", ``CakeML.Operations.Table.coverage),
  ("cakeMLEnvironment", ``CakeML.Environment.Table.coverage),
  ("cakeMLTyping", ``CakeML.Source.Table.coverage),
  ("cakeMLWeakening", ``CakeML.Weakening.Table.coverage),
  ("cakeMLCanonical", ``CakeML.Forms.Table.coverage),
  ("cakeMLReferences", ``CakeML.Ref.Article.Table.coverage),
  ("cakeMLPrograms", ``CakeML.Ref.Article.Programs.Table.coverage)]

private def fields (j : Json) (key : String) : IO (List (String × Json)) := do
  let obj ← IO.ofExcept (j.getObjVal? key >>= Json.getObj?)
  return obj.toList

/-- The laws that must define important constants of the two closed CakeML tables. -/
private def requirements : List (String × List (String × String × List String)) := [
  ("cakeMLReferences",[
    ("HOL4.ast.Open","datatype",["exp_11","exp_distinct","exp_induction"]),
    ("HOL4.ast.Assert","datatype",["exp_11","exp_distinct","exp_induction"]),
    ("HOL4.ast.Equality","datatype",["ops_op_distinct"]),
    ("HOL4.ast.PtrEq","datatype",["ops_op_distinct"]),
    ("HOL4.ast.Aalloc","datatype",["ops_op_distinct"]),
    ("HOL4.ast.StrScanEq","datatype",["ops_op_distinct"]),
    ("HOL4.ast.Aw8ScanEq","datatype",["ops_op_distinct"]),
    ("HOL4.ast.Arith","datatype",["prim_op_injective","prim_op_distinct"]),
    ("HOL4.ast.FFI","datatype",["prim_op_injective","prim_op_distinct"]),
    ("HOL4.ast.Aw8subBit","datatype",["prim_op_distinct"]),
    ("HOL4.bool.the_value","datatype",["bool_ITSELF_UNIQUE"]),
    ("HOL4.fcp.fcp_index","specification",["fcp_CART_EQ","fcp_FCP_BETA"]),
    ("HOL4.fcp.dimindex","specification",["fcp_dimindex_def","fcp_index_one","fcp_index_bit0"]),
    ("HOL4.words.w2n","equation",["words_w2n_def"]),
    ("HOL4.words.n2w","equation",["words_n2w_def"]),
    ("HOL4.int_bitwise.int_and","equation",["int_and_def"]),
    ("HOL4.integer.int_div","specification",["integer_int_div"]),
    ("HOL4.integer.int_quot","specification",["integer_int_quot"]),
    ("HOL4.machine_ieee.fp64_add","arbitrary",[]),
    ("HOL4.semanticPrimitives.do_arith","equation",["do_arith_def"]),
    ("HOL4.semanticPrimitives.do_conversion","equation",["do_conversion_def"]),
    ("HOL4.semanticPrimitives.do_test","equation",["do_test_def"]),
    ("HOL4.semanticPrimitives.do_compare","equation",["do_compare_def"]),
    ("HOL4.ffi.call_FFI","equation",["call_FFI_def"]),
    ("HOL4.ffi.recordtype\\.ffi_state\\.seldef\\.oracle","specification",["prim_ffi_equal"]),
    ("HOL4.typeSystem.type_e","specification",["type_e_rules","type_e_ind","type_e_cases"]),
    ("HOL4.typeSystem.type_p","specification",["type_p_rules","type_p_ind","type_p_cases"]),
    ("HOL4.typeSysProps.type_pes","equation",["type_pes_def"]),
    ("HOL4.typeSystem.type_es","specification",["type_e_rules","type_e_ind","type_e_cases"]),
    ("HOL4.typeSystem.type_op","specification",["ref_type_op","call_type_op","ops_type_op","prim_type_op"]),
    ("HOL4.typeSystem.is_value","specification",["is_value_def"]),
    ("HOL4.typeSystem.open_tenv","equation",["open_tenv_def"]),
    ("HOL4.typeSystem.extend_dec_tenv","equation",["extend_dec_tenv_def"]),
    ("HOL4.typeSystem.tveMask","equation",["tveMask_def"]),
    ("HOL4.typeSystem.type_shape","equation",["type_shape_def"]),
    ("HOL4.namespace.nsOpen","equation",["nsOpen_def"]),
    ("HOL4.semanticPrimitives.do_app","specification",["ref_allocate","ref_read","ref_write","ref_bad_args",
      "ops_do_app_misc","ops_do_app_vec","ops_do_app_arr","ops_do_app_str","ops_do_app_w8",
      "prim_do_app","prim_do_app_bytes"]),
    ("HOL4.evaluate.evaluate","specification",["ref_evaluate_app","call_evaluate","call_letrec",
      "data_evaluate_raise","data_evaluate_con","data_evaluate_log","data_evaluate_if",
      "match_evaluate_mat","match_evaluate_handle","match_evaluate_annotation",
      "open_evaluate_open","open_evaluate_assert","ops_evaluate_ptreq","ops_evaluate_app","prim_evaluate_app"]),
    ("HOL4.evaluate.evaluate_match","specification",["match_rows_nil","match_rows_cons"]),
    ("HOL4.evaluate.dec_clock","equation",["dec_clock_def"]),
    ("HOL4.semanticPrimitives.do_opapp","equation",["do_opapp_def"]),
    ("HOL4.semanticPrimitives.build_rec_env","equation",["build_rec_env_def"]),
    ("HOL4.semanticPrimitives.do_con_check","equation",["do_con_check_def"]),
    ("HOL4.semanticPrimitives.build_conv","equation",["build_conv_def"]),
    ("HOL4.semanticPrimitives.Boolv","equation",["Boolv_def"]),
    ("HOL4.semanticPrimitives.do_log","equation",["do_log_def"]),
    ("HOL4.semanticPrimitives.do_if","equation",["do_if_def"]),
    ("HOL4.semanticPrimitives.can_pmatch_all","equation",["can_pmatch_all_def"]),
    ("HOL4.semanticPrimitives.reorder_bindings","equation",["reorder_bindings_def"]),
    ("HOL4.semanticPrimitives.open_dec_env","equation",["open_dec_env_def"]),
    ("HOL4.semanticPrimitives.extend_dec_env","equation",["extend_dec_env_def"]),
    ("HOL4.semanticPrimitives.check_shape","equation",["check_shape_def"]),
    ("HOL4.semanticPrimitives.check_type","equation",["check_type_def"]),
    ("HOL4.semanticPrimitives.v_to_list","equation",["v_to_list_def"]),
    ("HOL4.semanticPrimitives.con_arity","equation",["con_arity_def"]),
    ("HOL4.semanticPrimitives.do_eq","equation",["do_eq_def"]),
    ("HOL4.semanticPrimitives.copy_array","equation",["copy_array_def"]),
    ("HOL4.semanticPrimitives.recordtype\\.state\\.seldef\\.ptr_eq_oracle","specification",["ops_state_ptreq"])]),
  ("cakeMLPrograms",[
    ("HOL4.ast.Dlet","datatype",["dec_11","dec_distinct","dec_induction"]),
    ("HOL4.ast.Dtype","datatype",["dec_11","dec_distinct","dec_induction"]),
    ("HOL4.ffi.Terminate","datatype",["behaviour_11","behaviour_distinct","behaviour_induction"]),
    ("HOL4.ffi.recordtype\\.ffi_state\\.seldef\\.oracle_fupd","specification",["ffi_state_accfupds"]),
    ("HOL4.llist.LCONS","datatype",["llist_LCONS_11","llist_LCONS_NOT_NIL","llist_llist_CASES","llist_llist_Axiom_1ue"]),
    ("HOL4.typeSystem.type_d","specification",["type_d_rules","type_d_ind","type_d_cases"]),
    ("HOL4.typeSystem.type_ds","specification",["type_d_rules","type_d_ind","type_d_cases"]),
    ("HOL4.evaluate.evaluate_decs","equation",["evaluate_decs_def"]),
    ("HOL4.typeSoundInvariants.type_sound_invariant","equation",["type_sound_invariant_def"]),
    ("HOL4.semantics.semantics_determ","equation",["semantics_determ_def"]),
    ("HOL4.semantics.semantics_prog","equation",["semantics_prog_def"]),
    ("HOL4.primTypes.prim_sem_env","equation",["prim_sem_env_def"]),
    ("HOL4.primTypes.prim_tenv","equation",["prim_tenv_def"]),
    ("HOL4.ast.ThunkOp","datatype",["op_11","op_distinct","op_induction"]),
    ("HOL4.ast.Eval","datatype",["op_distinct","op_induction"]),
    ("HOL4.ast.Env_id","datatype",["op_distinct","op_induction"]),
    ("HOL4.ast.AallocFixed","datatype",["op_distinct","op_induction"]),
    ("HOL4.semanticPrimitives.IsThunk","datatype",
      ["dest_thunk_ret_11","dest_thunk_ret_distinct","dest_thunk_ret_induction"]),
    ("HOL4.semanticPrimitives.thunk_op","equation",["thunk_op_def"]),
    ("HOL4.semanticPrimitives.do_unsafe_index_arith","equation",["do_unsafe_index_arith_def"]),
    ("HOL4.evaluate.do_eval_res","equation",["do_eval_res_def"])])]

def check (key : String) (model : Json) (tables : List (String × Json)) : IO Unit := do
  let articles ← IO.ofExcept (model.getObjValAs? (List Json) "articles")
  let mut proved := []
  let mut pending := 0
  for a in articles do
    let label ← IO.ofExcept (a.getObjValAs? String "article")
    let names := (← IO.FS.readFile s!"experiments/statements/{label}.names").splitOn "\n"
    let laws := (← fields a "axiomsByFact").map Prod.fst
    let outstanding ← IO.ofExcept (a.getObjValAs? (List String) "outstanding")
    let excluded ← IO.ofExcept (a.getObjValAs? (List String) "excluded")
    let all := laws ++ outstanding ++ excluded
    unless (names.filter (!·.isEmpty)).mergeSort == all.mergeSort &&
        (← IO.ofExcept (a.getObjValAs? Nat "exported")) == all.length &&
        (← IO.ofExcept (a.getObjValAs? Nat "proved")) == laws.length do
      throw <| IO.userError s!"incomplete coverage of {label}"
    pending := pending + outstanding.length
    proved := laws ++ proved
  let mappings ← fields model "mappings"
  let parameters := mappings.filterMap fun (n,m) =>
    if (m.getObjValAs? String "kind").toOption == some "parameter" then some n else none
  let expected := match key with
    | "cakeMLTyping" => ["HOL4.typeSystem.type_e", "HOL4.typeSystem.type_funs"]
    | "cakeMLCanonical" => ["HOL4.typeSystem.type_e"]
    | _ => []
  unless parameters.mergeSort == expected.mergeSort do
    throw <| IO.userError s!"unexpected parameter list for {key}: {parameters}"
  if let some required := requirements.lookup key then
    let inst ← IO.ofExcept (model.getObjValAs? String "modelInstance")
    unless inst == "Hol2Lean.CakeML.Ref.staticModel" && !(model.getObjVal? "modelParameter").isOk do
      throw <| IO.userError "the expression fragment must supply its own closed static model"
    -- Function typing is a second family. Its provider must be instantiated
    -- at the same concrete judgment, once for all shared constants.
    let provided ← (← fields model "providerInstances").mapM fun (n,p) => do
      return (n, ← IO.ofExcept p.getStr?)
    unless provided == [("Hol2Lean.CakeML.Expressions","Hol2Lean.CakeML.Ref.expressions")] do
      throw <| IO.userError s!"unexpected provider instances {provided}"
    for (n,kind,laws) in required do
      let some m := mappings.lookup n | throw <| IO.userError s!"missing reference mapping for {n}"
      let used ← IO.ofExcept (m.getObjValAs? (List String) "laws")
      unless (m.getObjValAs? String "kind").toOption == some kind && laws.all used.contains do
        throw <| IO.userError s!"expected checked defining laws {laws} for {n}"
  else if (model.getObjVal? "providerInstances").isOk then
    throw <| IO.userError s!"unexpected provider instances for {key}"
  let generated ← IO.ofExcept (model.getObjVal? "generated" >>= (·.getObjValAs? (List String) "constants"))
  unless generated.Nodup && generated.all (fun n => (mappings.lookup n).isSome) do
    throw <| IO.userError s!"invalid generated inventory for {key}"
  for (n,m) in mappings do
    let laws ← IO.ofExcept (m.getObjValAs? (List String) "laws")
    unless laws.all proved.contains do throw <| IO.userError s!"missing proof for {n}"
    for p in ← IO.ofExcept (m.getObjValAs? (List String) "providers") do
      let some provider := tables.lookup p | throw <| IO.userError s!"unknown provider {p}"
      discard <| IO.ofExcept (provider.getObjVal? "mappings" >>= (·.getObjVal? n))
  IO.println s!"{key}: {generated.length} generated constants, {mappings.length} mappings, {proved.length} proofs, {pending} open"

/-- Count each operation exactly once in the full theory. A statement
    translation by itself never contributes to the proved operation count. -/
private def operations (model : Json) : IO Json := do
  let articles ← IO.ofExcept (model.getObjValAs? (List Json) "articles")
  let some all := articles.find? (fun a =>
    (a.getObjValAs? String "article").toOption == some "holKernelComplete")
    | throw <| IO.userError "missing full holKernelProof coverage"
  let proved := (← fields all "axiomsByFact").map Prod.fst
  let pending ← IO.ofExcept (all.getObjValAs? (List String) "outstanding")
  let manifest ← IO.ofExcept (Json.parse (← IO.FS.readFile "experiments/statements/kernel.json"))
  let groups ← IO.ofExcept (manifest.getObjVal? "articles")
  let names (g : String) := IO.ofExcept (groups.getObjValAs? (List String) g)
  let rules := (← names "holKernelRefl") ++ (← names "holKernelTrans") ++ (← names "holKernelRules")
  let updates ← names "holKernelUpdates"
  unless rules.length == 13 && updates.length == 6 && (rules ++ updates).Nodup do
    throw <| IO.userError "unexpected operation inventory"
  let count (label : String) (group : List String) : IO (String × Json) := do
    let yes := group.filter proved.contains
    let todo := group.filter pending.contains
    unless yes.length + todo.length == group.length do
      throw <| IO.userError s!"unaccounted {label} contract"
    IO.println s!"{label}: {yes.length} of {group.length} certified"
    return (label, Json.mkObj [("proved",toJson yes),("outstanding",toJson todo)])
  return Json.mkObj [← count "inferences" rules, ← count "updates" updates]

run_cmd do
  let reports ← models.mapM fun (key,n) => do
    let .defnInfo d ← getConstInfo n | throwError "expected audit {n}"
    let .lit (.strVal s) := d.value | throwError "expected JSON for {n}"
    pure (key, ← ofExcept (Json.parse s))
  let tables ← reports.mapM fun (_,m) => do pure (← IO.ofExcept (m.getObjValAs? String "table"), m)
  for (key,m) in reports do check key m tables
  let some kernel := reports.lookup "holKernelProof" | throwError "missing kernel proof model"
  let result := Json.mkObj [("version", toJson 1), ("models", Json.mkObj reports),
    ("operations", ← operations kernel)]
  IO.FS.createDirAll ".replay"
  IO.FS.writeFile ".replay/statements.json" (result.pretty ++ "\n")

end Hol2Lean.StatementCoverage
