(* Project the clauses used by the reference fragment from CakeML's
   original theories. No changes are made to the upstream scripts. *)
Theory referenceFragment
Ancestors
  ast namespace typeSystem semanticPrimitives evaluate evaluateProps
  typeSoundInvariants typeSound
Libs
  preamble

Theorem ref_type_op:
  (∀ts t. type_op Opref ts t ⇔ ∃a. ts = [a] ∧ t = Tref a) ∧
  (∀ts t. type_op Opderef ts t ⇔ ts = [Tref t]) ∧
  (∀ts t. type_op Opassign ts t ⇔ ∃a. ts = [Tref a; a] ∧ t = Ttup [])
Proof
  rpt conj_tac >> Cases >> simp [type_op_def] >>
  Cases_on ‘t’ >> simp [type_op_def] >>
  Cases_on ‘t'’ >> simp [type_op_def]
QED

Theorem ref_allocate:
  ∀s ffi v. do_app (s,ffi) Opref [v] =
    SOME ((s ++ [Refv v],ffi),Rval (Loc T (LENGTH s)))
Proof
  simp [do_app_def,store_alloc_def]
QED

Theorem ref_read:
  ∀s ffi b n. do_app (s,ffi) Opderef [Loc b n] =
    case store_lookup n s of SOME (Refv v) => SOME ((s,ffi),Rval v) | _ => NONE
Proof
  simp [do_app_def]
QED

Theorem ref_write:
  ∀s ffi b n v. do_app (s,ffi) Opassign [Loc b n; v] =
    case store_assign n (Refv v) s of
      SOME s' => SOME ((s',ffi),Rval (Conv NONE [])) | NONE => NONE
Proof
  simp [do_app_def]
QED

Theorem ref_type_literals:
  (∀g d i t. type_e g d (Lit (IntLit i)) t ⇔ t = Tint) ∧
  (∀g d i t. type_e g d (Lit (Char i)) t ⇔ t = Tchar) ∧
  (∀g d i t. type_e g d (Lit (StrLit i)) t ⇔ t = Tstring) ∧
  (∀g d i t. type_e g d (Lit (Word8 i)) t ⇔ t = Tword8) ∧
  (∀g d i t. type_e g d (Lit (Word64 i)) t ⇔ t = Tword64) ∧
  (∀g d i t. type_e g d (Lit (Float64 i)) t ⇔ t = Tdouble)
Proof
  rpt conj_tac >> simp [Once type_e_cases]
QED

Theorem ref_type_var:
  ∀g d x t. type_e g d (Var x) t ⇔
    ∃n u args. n = LENGTH args ∧ EVERY (check_freevars (num_tvs d) []) args ∧
      lookup_var x d g = SOME (n,u) ∧ t = deBruijn_subst 0 args u
Proof
  simp [Once type_e_cases] >> metis_tac []
QED

Theorem ref_type_let:
  ∀g d x a b t. type_e g d (Let x a b) t ⇔
    ∃u. type_e g d a u ∧ type_e g (opt_bind_name x 0 u d) b t
Proof
  simp [Once type_e_cases]
QED

Theorem ref_type_fun:
  ∀g d x e t. type_e g d (Fun x e) t ⇔
    ∃a b. t = Tfn a b ∧ check_freevars (num_tvs d) [] a ∧
      type_e g (Bind_name x 0 a d) e b
Proof
  simp [Once type_e_cases]
QED

Theorem ref_type_app:
  ∀g d op es t. type_e g d (App op es) t ⇔
    ∃ts. type_es g d es ts ∧ type_op op ts t ∧ check_freevars (num_tvs d) [] t
Proof
  simp [Once type_e_cases]
QED

val _ = save_thm ("ref_type_es", List.nth (CONJUNCTS type_e_cases, 1))
val _ = save_thm ("ref_evaluate_length", CONJUNCT1 evaluate_length)

Theorem ref_evaluate_lit:
  ∀(st:'ffi semanticPrimitives$state) env l. evaluate st env [Lit l] = (st,Rval [Litv l])
Proof
  simp [Once evaluate_def]
QED

Theorem ref_evaluate_var:
  ∀(st:'ffi semanticPrimitives$state) env x. evaluate st env [Var x] =
    case nsLookup env.v x of
      NONE => (st,Rerr (Rabort Rtype_error))
    | SOME v => (st,Rval [v])
Proof
  simp [Once evaluate_def]
QED

Theorem ref_evaluate_fun:
  ∀(st:'ffi semanticPrimitives$state) env x e. evaluate st env [Fun x e] = (st,Rval [Closure env x e])
Proof
  simp [Once evaluate_def]
QED

Theorem ref_evaluate_let:
  ∀(st:'ffi semanticPrimitives$state) env x a b. evaluate st env [Let x a b] =
    case evaluate st env [a] of
      (s,Rval vs) => evaluate s (env with v := nsOptBind x (HD vs) env.v) [b]
    | (s,Rerr err) => (s,Rerr err)
Proof
  simp [Once evaluate_def]
QED

Theorem ref_evaluate_app:
  ∀(st:'ffi semanticPrimitives$state) env op es. (op = Opref ∨ op = Opderef ∨ op = Opassign) ⇒
    evaluate st env [App op es] =
    case evaluate st env (REVERSE es) of
      (s,Rval vs) =>
      (case do_app (s.refs,s.ffi) op (REVERSE vs) of
        NONE => (s,Rerr (Rabort Rtype_error))
      | SOME ((refs,ffi),r) => ((s with <|refs := refs; ffi := ffi|>),list_result r))
    | res => res
Proof
  rw [Once evaluate_def]
QED

(* Specialize the expression-list conjunct of exp_type_sound at zero
   binders, keeping the initial environment and the complete result. *)
Theorem ref_evaluate_sound:
  ∀(s:'ffi semanticPrimitives$state) env es r s' tenv ts m ctMap.
    evaluate s env es = (s',r) ∧ tenv_ok tenv ∧ good_ctMap ctMap ∧
    type_all_env ctMap m env tenv ∧
    (∀x k t. nsLookup tenv.v x = SOME (k,t) ⇒ k = 0) ∧
    type_s ctMap s.refs m ∧ type_es tenv Empty es ts ⇒
    ∃m'. type_s ctMap s'.refs m' ∧ store_type_extension m m' ∧
      s'.next_type_stamp = s.next_type_stamp ∧ s'.next_exn_stamp = s.next_exn_stamp ∧
      r ≠ Rerr (Rabort Rtype_error) ∧
      (∀vs. r = Rval vs ⇒ LIST_REL (type_v 0 ctMap m') vs ts)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [‘s’,‘env’,‘es’,‘r’,‘s'’,‘tenv’,‘Empty’,‘ts’,‘0’,‘m’]
    (CONJUNCT1 exp_type_sound)) >>
  simp [tenv_val_exp_ok_def, num_tvs_def, add_tenvE_def, bind_tvar_def] >>
  Cases_on ‘r’ >> simp [] >>
  Cases_on ‘e’ >> simp [] >- metis_tac [] >>
  Cases_on ‘a’ >> simp [] >> metis_tac []
QED

Theorem ref_op_distinct:
  Opref ≠ Opderef ∧ Opref ≠ Opassign ∧ Opderef ≠ Opassign
Proof
  simp []
QED

Theorem ref_expr_injective:
  (∀a b. Lit a = Lit b ⇔ a = b) ∧ (∀x y. Var x = Var y ⇔ x = y) ∧
  (∀f xs g ys. App f xs = App g ys ⇔ f = g ∧ xs = ys) ∧
  (∀x a y b. Fun x a = Fun y b ⇔ x = y ∧ a = b) ∧
  (∀x a b y c d. Let x a b = Let y c d ⇔ x = y ∧ a = c ∧ b = d)
Proof
  simp []
QED

Theorem ref_expr_distinct:
  ∀l x op es y e z a b.
    Lit l ≠ Var x ∧ Lit l ≠ App op es ∧ Lit l ≠ Fun y e ∧ Lit l ≠ Let z a b ∧
    Var x ≠ App op es ∧ Var x ≠ Fun y e ∧ Var x ≠ Let z a b ∧
    App op es ≠ Fun y e ∧ App op es ≠ Let z a b ∧ Fun y e ≠ Let z a b
Proof
  simp []
QED

(* Record exactly the state fields the fragment can observe or update. *)
Theorem ref_state_updates:
  ∀(s:'ffi semanticPrimitives$state) f g.
    (s with refs updated_by f).refs = f s.refs ∧
    (s with refs updated_by f).ffi = s.ffi ∧
    (s with ffi updated_by g).refs = s.refs ∧
    (s with ffi updated_by g).ffi = g s.ffi ∧
    (s with <|refs updated_by f; ffi updated_by g|>).next_type_stamp = s.next_type_stamp ∧
    (s with <|refs updated_by f; ffi updated_by g|>).next_exn_stamp = s.next_exn_stamp ∧
    (s with <|refs updated_by f; ffi updated_by g|>).clock = s.clock
Proof
  simp []
QED

(* Keep the original list reversal and result branches of op_type_sound. *)
Theorem ref_op_sound:
  ∀ctMap m vs op ts t store (ffi:'ffi ffi_state).
    good_ctMap ctMap ∧ (op = Opref ∨ op = Opderef ∨ op = Opassign) ∧
    type_s ctMap store m ∧ type_op op ts t ∧ check_freevars 0 [] t ∧
    LIST_REL (type_v 0 ctMap m) vs (REVERSE ts) ⇒
    ∃m' store' ffi' r.
      store_type_extension m m' ∧ type_s ctMap store' m' ∧
      do_app (store,ffi) op (REVERSE vs) = SOME ((store',ffi'),r) ∧
      case r of
        Rval v => type_v 0 ctMap m' v t
      | Rerr (Rraise v) => type_v 0 ctMap m' v Texn
      | Rerr (Rabort (Rffi_error _)) => T
      | Rerr (Rabort _) => F
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [‘ctMap’,‘m’,‘vs’,‘op’,‘ts’,‘t’,‘store’,‘ffi’] op_type_sound) >>
  rpt strip_tac >> gvs [] >> metis_tac []
QED

Theorem ref_bad_args:
  (∀s ffi vs. (∀v. vs ≠ [v]) ⇒ do_app (s,ffi) Opref vs = NONE) ∧
  (∀s ffi vs. (∀b i. vs ≠ [Loc b i]) ⇒ do_app (s,ffi) Opderef vs = NONE) ∧
  (∀s ffi vs. (∀b i v. vs ≠ [Loc b i; v]) ⇒ do_app (s,ffi) Opassign vs = NONE)
Proof
  rpt conj_tac >> rpt gen_tac >> Cases_on ‘vs’ >> simp [do_app_def] >>
  Cases_on ‘t’ >> simp [] >> Cases_on ‘h’ >> simp [] >>
  Cases_on ‘t'’ >> simp []
QED
