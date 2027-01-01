(* Extract the expression-list conjunct without specializing its environment,
   binder count, result or clock. Only the match conjunct is separated. *)
Theory callFragment
Ancestors
  ast namespace typeSystem semanticPrimitives evaluate typeSysProps typeSound
Libs
  preamble

val _ = save_thm ("expression_type_sound", GEN_ALL (CONJUNCT1 exp_type_sound))
val _ = save_thm ("expression_clock", CONJUNCT1 evaluate_clock)
val _ = save_thm ("value_instantiation", GEN_ALL typeSysPropsTheory.type_subst)

Theorem call_type_op:
  ∀ts t. type_op Opapp ts t ⇔ ∃a. ts = [Tfn a t; a]
Proof
  Cases >> simp [type_op_def] >> Cases_on ‘t’ >> simp [type_op_def] >>
  Cases_on ‘t'’ >> simp [type_op_def]
QED

Theorem call_type_letrec:
  ∀g d fs e t. type_e g d (Letrec fs e) t ⇔
    ∃bs. type_funs g (bind_var_list 0 bs d) fs bs ∧ type_e g (bind_var_list 0 bs d) e t
Proof
  simp [Once type_e_cases]
QED

Theorem call_is_value:
  (∀l. is_value (Lit l)) ∧ (∀x. is_value (Var x)) ∧
  (∀x e. is_value (Fun x e)) ∧ (∀op es. ¬is_value (App op es)) ∧
  (∀x a b. ¬is_value (Let x a b)) ∧ (∀fs e. ¬is_value (Letrec fs e))
Proof
  simp [is_value_def]
QED

Theorem call_syntax:
  Opapp ≠ Opref ∧ Opapp ≠ Opderef ∧ Opapp ≠ Opassign ∧
  (∀fs e gs b. Letrec fs e = Letrec gs b ⇔ fs = gs ∧ e = b) ∧
  (∀fs e l x op es y a z b c.
    Letrec fs e ≠ Lit l ∧ Letrec fs e ≠ Var x ∧ Letrec fs e ≠ App op es ∧
    Letrec fs e ≠ Fun y a ∧ Letrec fs e ≠ Let z b c)
Proof
  simp []
QED

Theorem call_evaluate:
  ∀(s:'ffi semanticPrimitives$state) env es. evaluate s env [App Opapp es] =
    case evaluate s env (REVERSE es) of
      (s', Rval vs) =>
        (case do_opapp (REVERSE vs) of
           SOME (env',e) => if s'.clock = 0 then (s', Rerr (Rabort Rtimeout_error))
                            else evaluate (dec_clock s') env' [e]
         | NONE => (s', Rerr (Rabort Rtype_error)))
    | res => res
Proof
  simp [Once evaluate_def]
QED

Theorem call_letrec:
  ∀(s:'ffi semanticPrimitives$state) env fs e. evaluate s env [Letrec fs e] =
    if ALL_DISTINCT (MAP (λ(f,x,b). f) fs) then
      evaluate s (env with v := build_rec_env fs env env.v) [e]
    else (s,Rerr (Rabort Rtype_error))
Proof
  simp [Once evaluate_def]
QED

Theorem call_clock_update:
  ∀(s:'ffi semanticPrimitives$state) f.
    (s with clock updated_by f).clock = f s.clock ∧
    (s with clock updated_by f).ffi = s.ffi ∧
    (s with clock updated_by f).refs = s.refs ∧
    (s with clock updated_by f).next_type_stamp = s.next_type_stamp ∧
    (s with clock updated_by f).next_exn_stamp = s.next_exn_stamp
Proof
  simp []
QED
