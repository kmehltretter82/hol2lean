(* Constructors, tuples, conditionals and exceptions. Each statement is a
   clause of CakeML's original definitions, without extra premises. *)
Theory dataFragment
Ancestors
  ast namespace typeSystem semanticPrimitives evaluate
Libs
  preamble

Theorem data_expr_injective:
  (∀a b. Raise a = Raise b ⇔ a = b) ∧
  (∀k es l fs. Con k es = Con l fs ⇔ k = l ∧ es = fs) ∧
  (∀f a b g c d. Log f a b = Log g c d ⇔ f = g ∧ a = c ∧ b = d) ∧
  (∀a b c x y z. If a b c = If x y z ⇔ a = x ∧ b = y ∧ c = z)
Proof
  simp []
QED

Theorem data_expr_distinct:
  (∀a k es f b c x y z. Raise a ≠ Con k es ∧ Raise a ≠ Log f b c ∧ Raise a ≠ If x y z ∧
    Con k es ≠ Log f b c ∧ Con k es ≠ If x y z ∧ Log f b c ≠ If x y z) ∧
  (∀a l x op es y e z b c fs. Raise a ≠ Lit l ∧ Raise a ≠ Var x ∧ Raise a ≠ App op es ∧
    Raise a ≠ Fun y e ∧ Raise a ≠ Let z b c ∧ Raise a ≠ Letrec fs e) ∧
  (∀k as l x op es y e z b c fs. Con k as ≠ Lit l ∧ Con k as ≠ Var x ∧ Con k as ≠ App op es ∧
    Con k as ≠ Fun y e ∧ Con k as ≠ Let z b c ∧ Con k as ≠ Letrec fs e) ∧
  (∀f a d l x op es y e z b c fs. Log f a d ≠ Lit l ∧ Log f a d ≠ Var x ∧ Log f a d ≠ App op es ∧
    Log f a d ≠ Fun y e ∧ Log f a d ≠ Let z b c ∧ Log f a d ≠ Letrec fs e) ∧
  (∀a d g l x op es y e z b c fs. If a d g ≠ Lit l ∧ If a d g ≠ Var x ∧ If a d g ≠ App op es ∧
    If a d g ≠ Fun y e ∧ If a d g ≠ Let z b c ∧ If a d g ≠ Letrec fs e)
Proof
  simp []
QED

Theorem data_lop_distinct:
  Andalso ≠ Orelse
Proof
  simp []
QED

Theorem data_is_value:
  (∀k es. is_value (Con k es) ⇔ EVERY is_value es) ∧ (∀e. ¬is_value (Raise e)) ∧
  (∀f a b. ¬is_value (Log f a b)) ∧ (∀a b c. ¬is_value (If a b c))
Proof
  simp [is_value_def, SF ETA_ss]
QED

Theorem data_type_raise:
  ∀g d e t. type_e g d (Raise e) t ⇔ check_freevars (num_tvs d) [] t ∧ type_e g d e Texn
Proof
  simp [Once type_e_cases]
QED

Theorem data_type_con:
  ∀g d k es t. type_e g d (Con (SOME k) es) t ⇔
    ∃tvs args fields i. t = Tapp args i ∧ EVERY (check_freevars (num_tvs d) []) args ∧
      LENGTH tvs = LENGTH args ∧
      type_es g d es (MAP (type_subst (alist_to_fmap (ZIP (tvs,args)))) fields) ∧
      nsLookup g.c k = SOME (tvs,fields,i)
Proof
  simp [Once type_e_cases] >> metis_tac []
QED

Theorem data_type_tuple:
  ∀g d es t. type_e g d (Con NONE es) t ⇔ ∃ts. t = Ttup ts ∧ type_es g d es ts
Proof
  simp [Once type_e_cases]
QED

Theorem data_type_log:
  ∀g d f a b t. type_e g d (Log f a b) t ⇔
    t = Tbool ∧ type_e g d a Tbool ∧ type_e g d b Tbool
Proof
  simp [Once type_e_cases]
QED

Theorem data_type_if:
  ∀g d a b c t. type_e g d (If a b c) t ⇔
    type_e g d a Tbool ∧ type_e g d b t ∧ type_e g d c t
Proof
  simp [Once type_e_cases]
QED

Theorem data_evaluate_raise:
  ∀(s:'ffi semanticPrimitives$state) env e. evaluate s env [Raise e] =
    case evaluate s env [e] of
      (s',Rval vs) => (s',Rerr (Rraise (HD vs)))
    | (s',Rerr err) => (s',Rerr err)
Proof
  simp [Once evaluate_def]
QED

Theorem data_evaluate_con:
  ∀(s:'ffi semanticPrimitives$state) env k es. evaluate s env [Con k es] =
    if do_con_check env.c k (LENGTH es) then
      case evaluate s env (REVERSE es) of
        (s',Rval vs) =>
          (case build_conv env.c k (REVERSE vs) of
             NONE => (s',Rerr (Rabort Rtype_error))
           | SOME v => (s',Rval [v]))
      | (s',Rerr err) => (s',Rerr err)
    else (s,Rerr (Rabort Rtype_error))
Proof
  simp [Once evaluate_def]
QED

Theorem data_evaluate_log:
  ∀(s:'ffi semanticPrimitives$state) env f a b. evaluate s env [Log f a b] =
    case evaluate s env [a] of
      (s',Rval vs) =>
        (case do_log f (HD vs) b of
           NONE => (s',Rerr (Rabort Rtype_error))
         | SOME (Exp e) => evaluate s' env [e]
         | SOME (Val v) => (s',Rval [v]))
    | (s',Rerr err) => (s',Rerr err)
Proof
  simp [Once evaluate_def]
QED

Theorem data_evaluate_if:
  ∀(s:'ffi semanticPrimitives$state) env a b c. evaluate s env [If a b c] =
    case evaluate s env [a] of
      (s',Rval vs) =>
        (case do_if (HD vs) b c of
           NONE => (s',Rerr (Rabort Rtype_error))
         | SOME e => evaluate s' env [e])
    | (s',Rerr err) => (s',Rerr err)
Proof
  simp [Once evaluate_def]
QED
