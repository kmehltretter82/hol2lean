(* Opened modules and shape assertions. Each statement is a clause of
   CakeML's original evaluator, without extra premises. *)
Theory openFragment
Ancestors
  ast namespace semanticPrimitives evaluate
Libs
  preamble

Theorem open_evaluate_open:
  ∀(s:'ffi semanticPrimitives$state) env path e. evaluate s env [Open path e] =
    case open_dec_env path env of
      NONE => (s,Rerr (Rabort Rtype_error))
    | SOME opened => evaluate s (extend_dec_env opened env) [e]
Proof
  simp [Once evaluate_def]
QED

Theorem open_evaluate_assert:
  ∀(s:'ffi semanticPrimitives$state) env e sa. evaluate s env [Assert e sa] =
    case evaluate s env [e] of
      (s',Rval vs) =>
        if check_shape env.c sa (HD vs) then (s',Rval vs)
        else (s',Rerr (Rabort Rtype_error))
    | (s',Rerr err) => (s',Rerr err)
Proof
  simp [Once evaluate_def]
QED
