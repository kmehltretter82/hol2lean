(* Pattern matching, handlers and annotations. Each statement is a clause of
   CakeML's original definitions, without extra premises. *)
Theory matchFragment
Ancestors
  ast namespace typeSystem typeSysProps semanticPrimitives evaluate
Libs
  preamble

Theorem match_expr_injective:
  (∀e r f s. Mat e r = Mat f s ⇔ e = f ∧ r = s) ∧
  (∀e r f s. Handle e r = Handle f s ⇔ e = f ∧ r = s) ∧
  (∀e t f u. Tannot e t = Tannot f u ⇔ e = f ∧ t = u) ∧
  (∀e l f m. Lannot e l = Lannot f m ⇔ e = f ∧ l = m)
Proof
  simp []
QED

Theorem match_expr_distinct:
  (∀a r b s c t d l. Mat a r ≠ Handle b s ∧ Mat a r ≠ Tannot c t ∧ Mat a r ≠ Lannot d l ∧
    Handle b s ≠ Tannot c t ∧ Handle b s ≠ Lannot d l ∧ Tannot c t ≠ Lannot d l) ∧
  (∀a r. (∀l. Mat a r ≠ Lit l) ∧ (∀e. Mat a r ≠ Raise e) ∧ (∀k es. Mat a r ≠ Con k es) ∧
    (∀x. Mat a r ≠ Var x) ∧ (∀op es. Mat a r ≠ App op es) ∧ (∀x e. Mat a r ≠ Fun x e) ∧
    (∀f b c. Mat a r ≠ Log f b c) ∧ (∀b c d. Mat a r ≠ If b c d) ∧
    (∀x b c. Mat a r ≠ Let x b c) ∧ (∀fs e. Mat a r ≠ Letrec fs e)) ∧
  (∀a r. (∀l. Handle a r ≠ Lit l) ∧ (∀e. Handle a r ≠ Raise e) ∧ (∀k es. Handle a r ≠ Con k es) ∧
    (∀x. Handle a r ≠ Var x) ∧ (∀op es. Handle a r ≠ App op es) ∧ (∀x e. Handle a r ≠ Fun x e) ∧
    (∀f b c. Handle a r ≠ Log f b c) ∧ (∀b c d. Handle a r ≠ If b c d) ∧
    (∀x b c. Handle a r ≠ Let x b c) ∧ (∀fs e. Handle a r ≠ Letrec fs e)) ∧
  (∀a t. (∀l. Tannot a t ≠ Lit l) ∧ (∀e. Tannot a t ≠ Raise e) ∧ (∀k es. Tannot a t ≠ Con k es) ∧
    (∀x. Tannot a t ≠ Var x) ∧ (∀op es. Tannot a t ≠ App op es) ∧ (∀x e. Tannot a t ≠ Fun x e) ∧
    (∀f b c. Tannot a t ≠ Log f b c) ∧ (∀b c d. Tannot a t ≠ If b c d) ∧
    (∀x b c. Tannot a t ≠ Let x b c) ∧ (∀fs e. Tannot a t ≠ Letrec fs e)) ∧
  (∀a m. (∀l. Lannot a m ≠ Lit l) ∧ (∀e. Lannot a m ≠ Raise e) ∧ (∀k es. Lannot a m ≠ Con k es) ∧
    (∀x. Lannot a m ≠ Var x) ∧ (∀op es. Lannot a m ≠ App op es) ∧ (∀x e. Lannot a m ≠ Fun x e) ∧
    (∀f b c. Lannot a m ≠ Log f b c) ∧ (∀b c d. Lannot a m ≠ If b c d) ∧
    (∀x b c. Lannot a m ≠ Let x b c) ∧ (∀fs e. Lannot a m ≠ Letrec fs e))
Proof
  simp []
QED

Theorem match_is_value:
  (∀e r. ¬is_value (Mat e r)) ∧ (∀e r. ¬is_value (Handle e r)) ∧
  (∀e t. is_value (Tannot e t) ⇔ is_value e) ∧ (∀e l. is_value (Lannot e l) ⇔ is_value e)
Proof
  simp [is_value_def]
QED

Theorem match_type_mat:
  ∀g d e rows t. type_e g d (Mat e rows) t ⇔
    ∃a. type_e g d e a ∧ rows ≠ [] ∧ type_pes (num_tvs d) 0 g d rows a t
Proof
  simp [Once type_e_cases, type_pes_def]
QED

Theorem match_type_handle:
  ∀g d e rows t. type_e g d (Handle e rows) t ⇔
    type_e g d e t ∧ rows ≠ [] ∧ type_pes (num_tvs d) 0 g d rows Texn t
Proof
  simp [Once type_e_cases, type_pes_def]
QED

Theorem match_type_annotation:
  (∀g d e a t. type_e g d (Tannot e a) t ⇔
    t = type_name_subst g.t a ∧ check_freevars_ast [] a ∧ check_type_names g.t a ∧
    type_e g d e (type_name_subst g.t a)) ∧
  (∀g d e l t. type_e g d (Lannot e l) t ⇔ type_e g d e t)
Proof
  conj_tac >> simp [Once type_e_cases] >> metis_tac []
QED

Theorem match_evaluate_mat:
  ∀(s:'ffi semanticPrimitives$state) env e rows. evaluate s env [Mat e rows] =
    case evaluate s env [e] of
      (s',Rval vs) =>
        if can_pmatch_all env.c s'.refs (MAP FST rows) (HD vs)
        then evaluate_match s' env (HD vs) rows bind_exn_v
        else (s',Rerr (Rabort Rtype_error))
    | (s',Rerr err) => (s',Rerr err)
Proof
  simp [Once evaluate_def]
QED

Theorem match_evaluate_handle:
  ∀(s:'ffi semanticPrimitives$state) env e rows. evaluate s env [Handle e rows] =
    case evaluate s env [e] of
      (s',Rval vs) => (s',Rval vs)
    | (s',Rerr (Rraise v)) =>
        if can_pmatch_all env.c s'.refs (MAP FST rows) v
        then evaluate_match s' env v rows v
        else (s',Rerr (Rabort Rtype_error))
    | (s',Rerr (Rabort a)) => (s',Rerr (Rabort a))
Proof
  simp [Once evaluate_def]
QED

Theorem match_evaluate_annotation:
  (∀(s:'ffi semanticPrimitives$state) env e t. evaluate s env [Tannot e t] = evaluate s env [e]) ∧
  (∀(s:'ffi semanticPrimitives$state) env e l. evaluate s env [Lannot e l] = evaluate s env [e])
Proof
  rpt strip_tac >> simp [Once evaluate_def]
QED

Theorem match_rows_nil:
  ∀(s:'ffi semanticPrimitives$state) env v x. evaluate_match s env v [] x = (s,Rerr (Rraise x))
Proof
  simp [Once evaluate_def]
QED

Theorem match_rows_cons:
  ∀(s:'ffi semanticPrimitives$state) env v p g e rows x.
    evaluate_match s env v ((p,g,e)::rows) x =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c s.refs p v [] of
        No_match => evaluate_match s env v rows x
      | Match_type_error => (s,Rerr (Rabort Rtype_error))
      | Match b =>
          case g of
            NONE => evaluate s (env with v := nsAppend (alist_to_ns b) env.v) [e]
          | SOME ge =>
              case evaluate s (env with v := nsAppend (alist_to_ns b) env.v) [ge] of
                (s',Rval vs) =>
                  if HD vs = Boolv T then
                    evaluate s' (env with v := nsAppend (alist_to_ns b) env.v) [e]
                  else if HD vs = Boolv F ∧ can_pmatch_all env.c s'.refs (MAP FST rows) v then
                    evaluate_match s' env v rows x
                  else (s',Rerr (Rabort Rtype_error))
              | (s',Rerr err) => (s',Rerr err)
    else (s,Rerr (Rabort Rtype_error))
Proof
  simp [Once evaluate_def]
QED
