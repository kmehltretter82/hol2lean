(* Export holSyntax with the termination theorems saved by the patched HOL4. *)
Theory termination
Ancestors
  holSyntax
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
    if not (null bad) then raise Fail ("Oracle in " ^ name) else
    print (String.concatWith "\t" ["EXPORT", name, Int.toString (List.length thms),
      Int.toString (List.length bad), Time.toString (Timer.checkRealTimer time)] ^ "\n")
  end

val (ends, facts) =
  List.partition (fn (n,_) => String.isSuffix "_termination" n) (DB.thms "holSyntax")
val _ = if length ends = 9 andalso length facts = 126 then ()
        else raise Fail "Expected 126 holSyntax facts and nine termination theorems"
val _ = export "holSyntax" facts
val _ = export "holSyntaxTermination"
  ([("relation_WF_DEF", DB.fetch "relation" "WF_DEF"),
    ("prim_rec_measure_def", DB.fetch "prim_rec" "measure_def")] @ ends)
