(* Export every stored definition, theorem and axiom of some finished HOL4
   theories to OpenTheory articles, without proofs. HOL4 loads a stored
   theorem with no proof attached, so the logger states it as an axiom. *)
Theory statements
Ancestors
  typeSound evaluateProps semantics holSyntaxExtra holKernelProof parmoveDefs parmoveReplay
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

(* What HOL4 states about the library constants that parmove uses. Its
   definitions of MAP, set, UPDATE_LIST, num, option and pair go through internal
   encodings. For these we take the equations that HOL4 derives from them. *)
val library = [
  ("bool", ["T_DEF","F_DEF","FORALL_DEF","EXISTS_DEF","AND_DEF","OR_DEF","NOT_DEF","COND_DEF",
    "IN_DEF","LET_DEF","BOOL_CASES_AX","ETA_AX","SELECT_AX"]),
  ("combin", ["UPDATE_def","o_DEF","I_THM"]),
  ("num", ["NOT_SUC","INV_SUC","INDUCTION"]),
  ("pair", ["FST","SND","PAIR","CLOSED_PAIR_EQ","UNCURRY","pair_CASE_def"]),
  ("option", ["NOT_NONE_SOME","SOME_11","option_induction","IS_SOME_DEF"]),
  ("list", ["NOT_NIL_CONS","list_11","list_INDUCT","list_case_def","APPEND","MAP","EVERY_DEF","NULL_DEF",
    "REVERSE_DEF","SNOC","FRONT_DEF","LAST_DEF","LIST_TO_SET_DEF","ALL_DISTINCT","ZIP_def","splitAtPki_def"]),
  ("misc", ["UPDATE_LIST_THM"])]

val _ = export "parmoveLibrary"
  (List.concat (map (fn (thy,l) => map (fn n => (thy ^ "_" ^ n, DB.fetch thy n)) l) library))
val _ = List.app (fn thy => export thy (DB.thms thy))
  ["ast", "semanticPrimitives", "evaluate", "semantics", "evaluateProps", "typeSystem", "typeSound",
   "holSyntax", "holSyntaxExtra", "holKernel", "holKernelProof", "parmoveDefs",
   "parmoveReplay"]
