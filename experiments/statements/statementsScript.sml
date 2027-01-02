(* Export every stored definition, theorem and axiom of some finished HOL4
   theories to OpenTheory articles, without proofs. HOL4 loads a stored
   theorem with no proof attached, so the logger states it as an axiom. *)
Theory statements
Ancestors
  typeSound evaluateProps semantics holSyntaxExtra holKernelProof parmoveDefs parmoveReplay candleRefl candleTrans functionTyping
  referenceFragment callFragment dataFragment matchFragment openFragment opsFragment primFragment primSemEnv
Libs
  preamble

val dir = valOf (OS.Process.getEnv "STATEMENTS")
val _ = Logging.set_tyop_name_handler (fn {Thy,Tyop} =>
  case (Thy,Tyop) of ("min","fun") => ([],"->") | ("min","bool") => ([],"bool")
                   | _ => (["HOL4",Thy],Tyop))
val _ = Logging.set_const_name_handler (fn {Thy,Name} =>
  case (Thy,Name) of ("min","=") => ([],"=") | ("arithmetic","NUMERAL") => (["Unwanted"],"id")
                   | _ => (["HOL4",Thy],Name))

fun export name thms =
  let
    val time = Timer.startRealTimer ()
    val art = TextIO.openOut (dir ^ "/" ^ name ^ ".art")
    val names = TextIO.openOut (dir ^ "/" ^ name ^ ".names")
    val () = Logging.raw_start_logging [] art
    val () = List.app (fn (n,th) =>
      (ignore (Logging.export_thm th); TextIO.output (names, n ^ "\n"))) thms
    val () = Logging.stop_logging ()
    val () = TextIO.closeOut names
    (* A theorem proved by cheat or another oracle fails this check. *)
    val bad = List.filter (fn (_,th) => not (preamble.check_tag (Thm.tag th))) thms
  in
    print (String.concatWith "\t" ["EXPORT", name, Int.toString (List.length thms),
      Int.toString (List.length bad), Time.toString (Timer.checkRealTimer time)] ^ "\n")
  end

(* What HOL4 states about library constants. Some of its definitions, such as
   those of MAP, set, num, option, pair and finite maps, go through internal
   encodings. For these we take the facts that HOL4 derives from them. *)
fun library name facts = export name
  (List.concat (map (fn (thy,l) => map (fn n => (thy ^ "_" ^ n, DB.fetch thy n)) l) facts))

val logic = ["T_DEF","F_DEF","FORALL_DEF","EXISTS_DEF","AND_DEF","OR_DEF","NOT_DEF","COND_DEF",
  "IN_DEF","LET_DEF","BOOL_CASES_AX","ETA_AX","SELECT_AX"]
val num = ("num", ["NOT_SUC","INV_SUC","INDUCTION"])
val pair = ["FST","SND","PAIR","CLOSED_PAIR_EQ","UNCURRY","pair_CASE_def"]
val option = ["NOT_NONE_SOME","SOME_11","option_induction"]
val list = ["NOT_NIL_CONS","list_11","list_INDUCT","list_case_def","APPEND","MAP","EVERY_DEF",
  "LIST_TO_SET_DEF","ALL_DISTINCT","SNOC"]

val _ = library "parmoveLibrary" [
  ("bool", logic), ("combin", ["UPDATE_def","o_DEF","I_THM"]), num, ("pair", pair),
  ("option", option @ ["IS_SOME_DEF"]),
  ("list", list @ ["NULL_DEF","REVERSE_DEF","FRONT_DEF","LAST_DEF","ZIP_def","splitAtPki_def"]),
  ("misc", ["UPDATE_LIST_THM"])]

(* Later exports do not change the numbering of earlier ones. *)
val _ = List.app (fn thy => export thy (DB.thms thy)) ["parmoveDefs", "parmoveReplay"]

val _ = library "holSyntaxLibrary" [
  ("bool", logic @ ["DATATYPE_TAG_DEF"]), ("combin", ["o_DEF","I_THM","K_THM"]), num,
  ("prim_rec", ["LESS_THM","NOT_LESS_0"]), ("arithmetic", ["ADD","BIT1","BIT2","NUMERAL_DEF","ALT_ZERO"]),
  ("pair", pair @ ["LEX_DEF"]), ("basicSize", ["pair_size_def"]), ("option", option),
  ("list", list @ ["EXISTS_DEF","FILTER","FLAT","FOLDR","GENLIST","LENGTH","LLEX_def","list_size_def"]),
  ("pred_set", ["GSPECIFICATION","EMPTY_DEF","INSERT_DEF","FINITE_DEF"]),
  ("relation", ["RTC_RULES","RTC_INDUCT","inv_image_def"]), ("sorting", ["SORTED_DEF"]),
  ("string", ["CHR_ORD","ORD_CHR","char_lt_def","string_lt_def","char_size_def"]),
  ("ternaryComparisons", ["ordering_distinct","ordering_nchotomy"]), ("toto", ["TO_of_LinearOrder"]),
  ("finite_map", ["FLOOKUP_EMPTY","FLOOKUP_UPDATE","FLOOKUP_EXT","fmap_INDUCT","FDOM_FEMPTY","FDOM_FUPDATE",
    "FRANGE_FLOOKUP"]), ("alist", ["alist_to_fmap_thm"]),
  ("mlstring", ["explode_implode","implode_explode","mlstring_lt_inv_image","mlstring_size_def"]),
  ("holSyntaxLib", ["result_11","result_distinct","result_induction","RESULT_def","CLASH_def","IS_RESULT_def",
    "IS_CLASH_def","REV_ASSOCD_def","ALPHAVARS_def","LIST_INSERT_def","LIST_UNION_def","INORDER_INSERT_def",
    "STRING_SORT_def"])]
val _ = export "holSyntax" (DB.thms "holSyntax")

val _ = List.app (fn thy => export thy (DB.thms thy))
  ["ast", "semanticPrimitives", "evaluate", "semantics", "evaluateProps", "typeSystem", "typeSound",
   "holSyntaxExtra", "holKernel", "holKernelProof"]

val _ = library "holKernelLibrary" [
  ("bool", ["literal_case_DEF"]), ("one", ["one"]),
  ("ml_translator", ["ptr_eq_def"]),
  ("ml_monadBase", ["exc_11", "exc_distinct", "exc_induction", "exc_case_def",
    "st_ex_return_def", "st_ex_bind_def", "st_ex_ignore_bind_def", "otherwise_def", "can_def"]),
  ("holSyntaxExtra", ["INSERT_LIST_def", "SUBTRACT_LIST_def", "UNION_LIST_def", "itlist_def"]),
  ("mlstring", ["strcat_thm", "compare_thm", "mlstring_le_thm", "mlstring_case_def"]),
  ("string", ["string_le_def"]), ("ternaryComparisons", ["ordering_case_def"]),
  ("relation", ["transitive_def", "total_def"]), ("sorting", ["PERM_DEF"]),
  ("mllist", ["sort_PERM", "sort_SORTED"]), ("option", ["option_case_def"])]

val _ = library "holKernelProofLibrary" [
  ("alist", ["ALOOKUP_def"]), ("ternaryComparisons", ["list_compare_def"]),
  ("holSyntaxExtra", ["FREES_def", "VARIANT'_def"])]

(* prepare.py keeps the original REFL_thm in its own theory after the prefix. *)
val _ = export "holKernelRefl" [("REFL_thm", DB.fetch "candleRefl" "REFL_thm")]
val _ = export "holKernelTrans" [("TRANS_thm", DB.fetch "candleTrans" "TRANS_thm")]

(* Keep the reuse test separate from the vocabulary and the two initial laws. *)
val _ = library "storeLibrary" [
  ("option", ["option_case_def"]),
  ("finite_map", ["FLOOKUP_FUNION", "SUBMAP_FLOOKUP_EQN"]),
  ("weakening", ["weakS_def"])]
fun store name facts = export name (map (fn n => (n, DB.fetch "typeSound" n)) facts)
val _ = store "storeExtension"
  ["store_type_extension_def", "store_type_extension_refl", "store_type_extension_trans"]
val _ = store "storeWeakS" ["store_type_extension_weakS"]

fun selected thy name facts = export name (map (fn n => (n, DB.fetch thy n)) facts)
fun dataFacts name = map (fn s => name ^ "_" ^ s)
  ["11", "distinct", "induction", "nchotomy", "case_def"]
val _ = library "storeOpsLibrary" [
  ("list", ["HD", "TL_DEF", "EL", "LUPDATE_def", "MEM"]),
  ("finite_map", ["FEVERY_ALL_FLOOKUP"])]
val _ = selected "ast" "thunkMode"
  ["thunk_mode_distinct", "thunk_mode_induction", "thunk_mode_nchotomy", "thunk_mode_case_def"]
val _ = selected "semanticPrimitives" "storeOps"
  (dataFacts "store_v" @ ["store_v_same_type_def", "empty_store_def", "store_lookup_def",
    "store_assign_def", "store_alloc_def"] @ dataFacts "stamp" @ ["same_type_def"])
val _ = selected "typeSystem" "storeTypes"
  (dataFacts "t" @ ["check_freevars_def", "type_subst_def", "prim_type_nums_def"] @
    List.concat (map (fn s => ["T" ^ s ^ "_num_def", "T" ^ s ^ "_def"])
      ["array", "bool", "char", "exn", "fn", "int", "list", "ref", "string", "tup",
       "vector", "word64", "word8", "word8array", "double"]))
val _ = selected "typeSoundInvariants" "storeInvariants"
  (dataFacts "store_t" @ ["ctMap_ok_def", "type_sv_def", "type_s_def", "type_s_reference",
    "constructor_type_stamp_index"])
val _ = selected "weakening" "storeWeakening"
  ["weakCT_def", "weakCT_refl", "weakCT_trans", "weakCT2", "weakS_refl", "weakS_bind",
   "type_sv_weakening", "type_s_weakening"]
val _ = selected "weakening" "valueWeakening" ["type_v_weakening"]
val _ = store "storeSound" ["store_assign_type_sound", "store_alloc_type_sound"]

val _ = library "valueLibrary" [("finite_map", ["FUPDATE_LIST_THM"]),
  ("alist", ["ALOOKUP_def"]), ("list", ["LIST_REL_def", "ZIP_def", "REVERSE_DEF"])]
val _ = selected "namespace" "cakeNamespace"
  (dataFacts "id" @ ["namespace_11","namespace_induction","namespace_nchotomy","namespace_case_def",
   "nsLookup_def","nsLookupMod_def","nsSub_def","nsAll2_def","nsAll_def","nsEmpty_def",
   "nsBind_def","nsAppend_def","nsLift_def","alist_to_ns_def","nsBindList_def","nsOptBind_def",
   "nsSing_def","mk_id_def","id_to_n_def","id_to_mods_def"])
val _ = selected "ast" "cakeLiteral" (dataFacts "lit")
val _ = selected "semanticPrimitives" "cakeSemEnv"
  ["sem_env_11","sem_env_nchotomy","sem_env_induction","sem_env_case_def",
    "recordtype_sem_env_seldef_v_def","recordtype_sem_env_seldef_c_def"]
val _ = selected "semanticPrimitives" "cakeValue" (dataFacts "v")
val _ = selected "typeSystem" "cakeTypeEnv"
  (dataFacts "tenv_val_exp" @ ["bind_tvar_def","bind_var_list_def","num_tvs_def","type_env_11",
    "type_env_nchotomy","type_env_induction","type_env_case_def","recordtype_type_env_seldef_v_def",
    "recordtype_type_env_seldef_c_def","recordtype_type_env_seldef_t_def"])
val _ = selected "typeSoundInvariants" "cakeValueTyping"
  ["tenv_abbrev_ok_def","tenv_ctor_ok_def","tenv_val_ok_def","tenv_ok_def","tenv_val_exp_ok_def",
   "type_ctor_def","add_tenvE_def","type_v_rules","type_v_ind","type_v_cases","type_v_reference",
   "type_all_env_def","type_all_env_reference"]
val _ = library "environmentSets" [("pair", ["setSND_def"]),
  ("pred_set", ["IN_UNION", "IN_IMAGE", "IN_BIGUNION"]),
  ("namespace", ["namespaceSET3_thm"]), ("semanticPrimitives", ["sem_envSET_thm"])]

val _ = export "cakeFunctions"
  (map (fn n => (n, DB.fetch "functionTyping" n)) ["type_funs_nil","type_funs_cons","type_funs_cases"] @
   [("find_recfun_def",DB.fetch "semanticPrimitives" "find_recfun_def")])
val _ = selected "typeSysProps" "cakeFunctionLookup"
  ["type_funs_Tfn","type_funs_lookup","type_funs_find_recfun","type_recfun_lookup"]
val _ = store "cakeCanonical" ["prim_canonical_values_thm"]

val _ = selected "typeSystem" "refBindings"
  ["deBruijn_inc_def","deBruijn_subst_def","opt_bind_name_def","tveLookup_def",
   "lookup_varE_def","lookup_var_def"]
fun refs name facts = selected "referenceFragment" name facts
val _ = refs "refSyntax" ["ref_expr_injective","ref_expr_distinct","ref_op_distinct"]
val _ = refs "refTyping" ["ref_type_op","ref_type_literals","ref_type_var","ref_type_let",
  "ref_type_fun","ref_type_app","ref_type_es"]
val _ = selected "semanticPrimitives" "refResults"
  (dataFacts "abort" @ dataFacts "error_result" @ dataFacts "result" @ ["recordtype_sem_env_seldef_v_fupd_def"])
val _ = refs "refPrimitives" ["ref_allocate","ref_read","ref_write","ref_state_updates"]
val _ = export "refEvaluation"
  (map (fn n => (n, DB.fetch "referenceFragment" n)) ["ref_evaluate_lit","ref_evaluate_var",
    "ref_evaluate_fun","ref_evaluate_let","ref_evaluate_app","ref_evaluate_length"] @
   map (fn n => (n, DB.fetch "evaluateProps" n)) ["evaluate_nil","evaluate_cons","evaluate_sing"] @
   [("list_result_def", DB.fetch "evaluate" "list_result_def")])
val _ = export "refConstructors"
  (map (fn n => (n, DB.fetch "semanticPrimitives" n)) ["bind_stamp_def","chr_stamp_def",
    "div_stamp_def","subscript_stamp_def","bool_type_num_def","list_type_num_def"] @
   map (fn n => (n, DB.fetch "typeSoundInvariants" n)) ["ctMap_has_exns_def","ctMap_has_bools_def",
    "ctMap_has_lists_def","good_ctMap_def"])
val _ = refs "refSoundness" ["ref_op_sound","ref_evaluate_sound"]
val _ = library "refArithmetic" [("arithmetic",["SUB_0","SUB_MONO_EQ"])]
val _ = refs "refReject" ["ref_bad_args"]

fun calls name facts = selected "callFragment" name facts
val _ = calls "callSyntax" ["call_syntax","call_type_op","call_type_letrec","call_is_value"]
val _ = export "callRuntime"
  (map (fn n => (n, DB.fetch "semanticPrimitives" n)) ["build_rec_env_def","do_opapp_def"] @
   [("dec_clock_def",DB.fetch "evaluate" "dec_clock_def"),
    ("recordtype_type_env_seldef_v_fupd_def",DB.fetch "typeSystem" "recordtype_type_env_seldef_v_fupd_def")])
val _ = export "callEvaluation"
  (("arithmetic_LESS_OR_EQ",DB.fetch "arithmetic" "LESS_OR_EQ") ::
   map (fn n => (n, DB.fetch "callFragment" n)) ["call_evaluate","call_letrec","call_clock_update","expression_clock"])
val _ = export "callSoundness"
  (("opapp_type_sound",DB.fetch "typeSound" "opapp_type_sound") ::
   map (fn n => (n, DB.fetch "callFragment" n)) ["value_instantiation","expression_type_sound"])

fun data name facts = selected "dataFragment" name facts
val _ = data "dataSyntax" ["data_expr_injective","data_expr_distinct","data_lop_distinct","data_is_value"]
val _ = data "dataTyping" ["data_type_raise","data_type_con","data_type_tuple","data_type_log","data_type_if"]
val _ = selected "semanticPrimitives" "dataRuntime"
  (dataFacts "exp_or_val" @ ["Boolv_def","do_con_check_def","build_conv_def","do_log_def","do_if_def"])
val _ = data "dataEvaluation" ["data_evaluate_raise","data_evaluate_con","data_evaluate_log","data_evaluate_if"]

val basicFacts = ["11","distinct","induction"]
fun matches name facts = selected "matchFragment" name facts
val _ = library "matchLibrary" [("bool",["RES_FORALL_DEF"]), ("option",["THE_DEF"]), ("sorting",["PERM_DEF"])]
val _ = selected "ast" "matchPatterns"
  (List.concat (map (fn t => map (fn f => t ^ "_" ^ f) basicFacts) ["ast_t","pat","locs"]) @ ["pat_bindings_def"])
val _ = matches "matchSyntax" ["match_expr_injective","match_expr_distinct","match_is_value"]
val _ = selected "typeSystem" "matchPatternTyping" ["check_freevars_ast_def","check_type_names_def",
  "type_name_subst_def","type_p_rules","type_p_ind","type_p_cases"]
val _ = export "matchTyping"
  (("type_pes_def",DB.fetch "typeSysProps" "type_pes_def") ::
   map (fn n => (n, DB.fetch "matchFragment" n)) ["match_type_mat","match_type_handle","match_type_annotation"])
val _ = selected "semanticPrimitives" "matchRuntime"
  (dataFacts "match_result" @ ["lit_same_type_def","same_ctor_def","reorder_bindings_def","pmatch_def",
    "can_pmatch_all_def","bind_exn_v_def"])
val _ = matches "matchEvaluation" ["match_evaluate_mat","match_evaluate_handle","match_evaluate_annotation",
  "match_rows_nil","match_rows_cons"]
val _ = selected "typeSound" "matchSoundness" ["pat_type_sound","exp_type_sound"]

(* All expression forms are present from here on, so the original theorems
   about the expression type and its typing relation are exported whole. *)
val _ = library "openLibrary" [("list",["NULL_DEF"]), ("option",["IS_SOME_DEF"]), ("rich_list",["REPLICATE"]),
  ("pair",["setFST_def"]), ("bnfPrelims",["IN_optSET"])]
val _ = export "openNamespace" [("nsOpen_def",DB.fetch "namespace" "nsOpen_def")]
val _ = selected "ast" "openSyntax" (["word_size_distinct","word_size_induction"] @
  List.concat (map (fn t => map (fn f => t ^ "_" ^ f) basicFacts) ["prim_type","shape_assert","exp"]))
val _ = selected "typeSystem" "openTyping" ["recordtype_type_env_seldef_c_fupd_def",
  "recordtype_type_env_seldef_t_fupd_def","extend_dec_tenv_def","open_tenv_def","tveMask_def","t_of_def",
  "type_shape_def","is_value_def","type_e_rules","type_e_ind","type_e_cases"]
val _ = selected "semanticPrimitives" "openRuntime" ["recordtype_sem_env_seldef_c_fupd_def","extend_dec_env_def","open_dec_env_def","v_to_list_def",
  "check_type_def","con_arity_def","check_shape_def"]
val _ = selected "openFragment" "openEvaluation" ["open_evaluate_open","open_evaluate_assert"]
val _ = selected "typeSound" "openSoundness" ["shape_type_sound"]

fun ops name facts = selected "opsFragment" name facts
val _ = library "opsLibrary" [
  ("combin",["UPDATE_def"]),
  ("arithmetic",["GREATER_EQ"]),
  ("list",["TAKE_def","DROP_def"]),
  ("rich_list",["SPLITP"]),
  ("integer",["int_cases","INT_INJ","int_eq_calculate","INT_LT_CALCULATE","INT_LE_LT","INT_ADD_CALCULATE","INT_ABS","Num"]),
  ("mlstring",["LENGTH_explode","strcat_thm","scan_eq_def","scan_neq_def"]),
  ("misc",["shift_seq_def"])]
val _ = ops "opsSyntax" ["ops_op_distinct"]
val _ = ops "opsTyping" ["ops_type_op"]
val _ = export "opsRuntime" (
  map (fn n => (n, DB.fetch "semanticPrimitives" n))
    (dataFacts "eq_result" @ ["sub_exn_v_def","list_to_v_def","v_to_char_list_def","vs_to_string_def",
      "copy_array_def","ctor_same_type_def","do_eq_def"]) @
  map (fn n => (n, DB.fetch "opsFragment" n))
    ["ops_do_app_misc","ops_do_app_vec","ops_do_app_arr","ops_do_app_str","ops_do_app_w8","ops_state_ptreq"])
val _ = ops "opsEvaluation" ["ops_evaluate_ptreq","ops_evaluate_app"]
val _ = selected "typeSound" "opsSoundness" ["op_type_sound"]

(* The remaining typed operators. Their word operations come from HOL4's
   finite Cartesian products, so the defining equations are exported too. *)
fun prims name facts = selected "primFragment" name facts
val enumFacts = ["distinct","induction","case_def"]
val basicEnum = ["distinct","induction"]
fun facts kinds t = map (fn f => t ^ "_" ^ f) kinds
val _ = library "primLibrary" [
  ("bool",["ITSELF_UNIQUE"]),
  ("sum",["INR_INL_11","sum_distinct","sum_INDUCT","sum_case_def"]),
  ("arithmetic",["MULT","GREATER_DEF","EXP","ODD","DIVISION","DIV_0","MOD_0"]),
  ("pred_set",["UNIV_DEF","CARD_DEF"]),
  ("integer",["int_sub","int_gt","int_ge","INT_MUL_CALCULATE","int_exp","int_div","int_mod","int_quot","int_rem"]),
  ("mlstring",["mlstring_lt_inv_image","mlstring_le_thm","mlstring_gt_thm","mlstring_ge_thm",
    "fast_lt_def","fast_le_def","fast_gt_def","fast_ge_def"])]
val _ = library "primWords" [
  ("fcp",["dimindex_def","index_one","index_bit0","finite_bit0","CART_EQ","FCP_BETA","FCP_UPDATE_def"]),
  ("bit",["MOD_2EXP_def","DIV_2EXP_def","BITS_def","BIT_def","SBIT_def"]),
  ("sum_num",["SUM_def"]),
  ("words",["dimword_def","w2n_def","n2w_def","word_2comp_def","word_add_def","word_sub_def",
    "word_and_def","word_or_def","word_xor_def","word_msb_def","word_lsl_def","word_lsr_def",
    "word_asr_def","word_ror_def"]),
  ("integer_word",["i2w_def"]),
  ("mlstring",["char_to_word8_def","word8_to_char_def"])]
val _ = selected "int_bitwise" "primBits" ["int_not_def","bits_of_num_def","bits_of_int_def",
  "num_of_bits_def","int_of_bits_def","bits_bitwise_def","int_bitwise_def","int_and_def","int_or_def",
  "int_xor_def","int_shift_def"]
val _ = export "primSyntax"
  (map (fn n => (n, DB.fetch "ast" n))
    (List.concat (map (facts enumFacts) ["shift","div_round","opb"] @ [dataFacts "arith", facts basicFacts "test"]) @
      ["word_size_case_def","prim_type_case_def"]) @
   map (fn n => (n, DB.fetch "primFragment" n)) ["prim_op_injective","prim_op_distinct"])
val _ = export "primTyping"
  (map (fn n => (n, DB.fetch "typeSystem" n))
    ["supported_test_def","supported_arith_def","supported_conversion_def"] @
   [("prim_type_op", DB.fetch "primFragment" "prim_type_op")])
val _ = export "primForeign"
  (map (fn n => (n, DB.fetch "ffi" n))
    (List.concat (map (facts basicEnum) ["ffi_outcome","shmem_op"] @
      map (facts basicFacts) ["ffiname"] @
      map dataFacts ["oracle_result","ffi_result"]) @
      ["io_event_11","io_event_induction","final_event_11","final_event_induction","call_FFI_def"]) @
   map (fn n => (n, DB.fetch "primFragment" n)) ["prim_ffi_updates","prim_ffi_equal"])
val _ = export "primRuntime"
  (map (fn n => (n, DB.fetch "binary_ieee" n)) ["rounding_distinct","rounding_induction"] @
   map (fn n => (n, DB.fetch "fpSem" n)) ["fix_NaN_def","fp_cmp_def"] @
   map (fn n => (n, DB.fetch "semanticPrimitives" n))
    (dataFacts "cmp_result" @ ["chr_exn_v_def","div_exn_v_def","compare_int_def","compare_lit_def",
      "compare_stamp_def","do_compare_def","ws_to_chars_def","chars_to_ws_def","shift8_lookup_def",
      "shift64_lookup_def","dest_Litv_def","the_Litv_IntLit_def","the_Litv_Word8_def",
      "the_Litv_Word64_def","the_Litv_Float64_def","the_Litv_Char_def","the_Boolv_def","num_cmp_def",
      "int_cmp_def","str_cmp_def","do_test_def","do_arith_def","do_conversion_def"]) @
   map (fn n => (n, DB.fetch "primFragment" n)) ["prim_do_app","prim_do_app_bytes"])
val _ = prims "primEvaluation" ["prim_evaluate_app"]

(* Declarations, whole programs and CakeML's initial state. These are the
   original theorems. The states and the two soundness theorems are complete. *)
val _ = library "progLibrary" [
  ("bool",["EXISTS_UNIQUE_DEF"]),
  ("pred_set",["INTER_DEF","DISJOINT_DEF","SUBSET_DEF","DIFF_DEF"]),
  ("option",["OPTION_ALL_def","OPTION_MAP_DEF"]),
  ("list",["MAP2_DEF","isPREFIX"]),
  ("indexedLists",["MAPi_def"]),
  ("finite_map",["FLOOKUP_o_f"]),
  ("llist",["LCONS_11","LCONS_NOT_NIL","llist_CASES","llist_Axiom_1ue","LTAKE_THM","toList_THM",
    "fromList_def","LPREFIX_def"]),
  ("lprefix_lub",["lprefix_lub_def"])]
val _ = selected "ast" "progSyntax" (dataFacts "dec")
val _ = selected "semanticPrimitives" "progStates"
  (List.concat (map (facts ["component_equality","accfupds"]) ["source_eval_state","state"]))
val _ = selected "typeSystem" "progTyping" ["tscheme_inst_def","tenv_add_tvs_def","type_pe_determ_def",
  "check_ctor_tenv_def","build_ctor_tenv_def","tenvLift_def","type_d_rules","type_d_ind","type_d_cases"]
val _ = selected "semanticPrimitives" "progRuntime" ["check_exp_constructors_def","check_dup_ctors_def",
  "build_constrs_def","build_tdefs_def","combine_dec_result_def","declare_env_def"]
val _ = selected "evaluate" "progEvaluation" ["evaluate_decs_def"]
val _ = selected "typeSoundInvariants" "progInvariants" ["datatype_signature_def",
  "preserves_datatype_signatures_def","consistent_ctMap_def","type_sound_invariant_def"]
val _ = selected "typeSound" "progDeclarations" ["decs_type_sound"]
val _ = selected "ffi" "progBehaviour"
  (facts ["component_equality","accfupds"] "ffi_state" @ List.concat (map dataFacts ["outcome","behaviour"]))
val _ = selected "semantics" "progSemantics" ["evaluate_prog_with_clock_def","semantics_determ_def",
  "semantics_prog_def"]
val _ = selected "typeSound" "progSoundness" ["semantics_type_sound"]
val _ = export "progInitial"
  (map (fn n => (n, DB.fetch "primTypes" n))
    ["prim_types_program_def","add_to_sem_env_def","prim_sem_env_def","prim_tenv_def","prim_type_ids_def"] @
   map (fn n => (n, DB.fetch "primSemEnv" n)) ["prim_sem_env_eq","prim_type_sound_invariants"])

(* The operators without a type, among them thunks and Eval. With these, the
   operator type and the rules for typing and evaluation are complete. *)
val _ = selected "ast" "fullOperators"
  (List.concat (map dataFacts ["thunk_op","op"]) @ ["lop_induction"])
val _ = selected "typeSystem" "fullTyping" ["type_op_def"]
val _ = export "fullRuntime"
  (map (fn n => (n, DB.fetch "semanticPrimitives" n))
    (dataFacts "dest_thunk_ret" @ ["dest_thunk_def","update_thunk_def","bad_thunk_update_def","thunk_op_def",
      "xor_bytes_def","index_in_bounds_def","index_witness_length_def","unsafe_index_bound_def",
      "do_unsafe_index_arith_def","do_unsafe_index_test_def","nat_to_v_def","data_v_def","eval_error_msg_def",
      "do_eval_def","do_eval_init_def","reset_env_generation_def","do_app_def"]) @
   map (fn n => (n, DB.fetch "evaluate" n)) ["skip_ptr_eq_def","do_eval_res_def"])
val _ = selected "evaluate" "fullEvaluation" ["evaluate_def"]
