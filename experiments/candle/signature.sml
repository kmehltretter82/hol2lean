
(* Record polymorphic schemes from the loaded theories before the logger
   serializes the proof. Names follow loggingHolKernel.sml. Only entries
   referenced by the raw article are kept by the export script. *)
val _ =
  let
    open OpenTheoryMap
    val consts = const_to_ot_map ()
    val tyops = tyop_to_ot_map ()
    fun name table key fallback =
      otname_to_string (case Map.peek (table,key) of
          SOME x => x
        | NONE => fallback)
    fun opName thy opn =
      name tyops {Thy=thy,Tyop=opn}
        (case (thy,opn) of
           ("min","fun") => ([],"->")
         | ("min","bool") => ([],"bool")
         | _ => (["HOL4",thy],opn))
    fun constName thy c =
      name consts {Thy=thy,Name=c}
        (case (thy,c) of
           ("min","=") => ([],"=")
         | ("arithmetic","NUMERAL") => (["Unwanted"],"id")
         | _ => (["HOL4",thy],c))
    fun scheme t =
      if Type.is_vartype t then [Type.dest_vartype t]
      else let val {Thy,Tyop,Args} = Type.dest_thy_type t
           in List.concat (List.map scheme Args) @
              [Int.toString (List.length Args) ^ ":" ^ opName Thy Tyop] end
    val out = TextIO.openOut "theory-signatures.tsv"
    fun write tm =
      let val {Thy,Name,Ty} = Term.dest_thy_const tm
      in TextIO.output (out, constName Thy Name ^ "\t" ^
                            String.concatWith " " (scheme Ty) ^ "\n") end
    val _ = List.app write (Term.all_consts ())
  in TextIO.closeOut out end
