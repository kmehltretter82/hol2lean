(* The final clauses of the mutual rules and cases concern type_funs.
   Save them in HOL4 so that the statement exporter can reload them
   without replaying the conjunction eliminations. *)
Theory functionTyping
Ancestors
  typeSystem
Libs
  preamble

val funCons :: funNil :: _ = rev (CONJUNCTS (DB.fetch "typeSystem" "type_e_rules"))
val funCases = List.last (CONJUNCTS (DB.fetch "typeSystem" "type_e_cases"))
val _ = save_thm ("type_funs_nil",funNil)
val _ = save_thm ("type_funs_cons",funCons)
val _ = save_thm ("type_funs_cases",funCases)
