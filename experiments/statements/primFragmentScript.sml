(* Project the arithmetic, comparison, conversion, bit, byte-array and foreign
   call operators from CakeML's original theories. Together with the earlier
   fragments this covers every operator that type_op accepts. No upstream
   files are changed. *)
Theory primFragment
Ancestors
  ast namespace typeSystem typeSysProps ffi semanticPrimitives evaluate evaluateProps
  typeSoundInvariants typeSound
Libs
  preamble

Theorem prim_op_injective:
  (∀a b t u. Arith a t = Arith b u ⇔ a = b ∧ t = u) ∧
  (∀a b t u. FromTo a t = FromTo b u ⇔ a = b ∧ t = u) ∧
  (∀a b t u. Test a t = Test b u ⇔ a = b ∧ t = u) ∧
  (∀m n. FFI m = FFI n ⇔ m = n)
Proof
  simp []
QED

Theorem prim_op_distinct:
  ∀a t from to test u n. ALL_DISTINCT [
    Opref; Opderef; Opassign; Opapp;
    ListAppend;
    VfromList; Vsub; Vlength; CopyVecVec;
    Aalloc; AallocEmpty; Asub; Alength; Aupdate; CopyVecArr; CopyArrVec; CopyArrArr;
    Implode; Explode; Strsub; Strlen; Strcat; CopyStrStr; StrScanEq; StrScanNeq;
    Aw8alloc; Aw8sub; Aw8length; Aw8update; CopyAw8Aw8; Aw8ScanEq; Aw8ScanNeq;
    ConfigGC; Equality; PtrEq;
    Arith a t; FromTo from to; Test test u; PolyCompare; FFI n;
    Aw8subBit; Aw8updateBit; CopyStrAw8; CopyAw8Str]
Proof
  simp []
QED

Theorem prim_type_op:
  (∀a ty ts t. type_op (Arith a ty) ts t ⇔
     EVERY (λarg. arg = t_of ty) ts ∧ t = t_of ty ∧ supported_arith a ty = SOME (LENGTH ts)) ∧
  (∀a b ts t. type_op (FromTo a b) ts t ⇔
     ts = [t_of a] ∧ t = t_of b ∧ supported_conversion a b) ∧
  (∀test ty ts t. type_op (Test test ty) ts t ⇔
     ts = [t_of ty; t_of ty] ∧ t = Tbool ∧ supported_test test ty) ∧
  (∀ts t. type_op PolyCompare ts t ⇔ ∃a. ts = [a; a] ∧ t = Tint) ∧
  (∀n ts t. type_op (FFI n) ts t ⇔ ts = [Tstring; Tword8array] ∧ t = Ttup []) ∧
  (∀ts t. type_op Aw8subBit ts t ⇔ ts = [Tword8array; Tint] ∧ t = Tbool) ∧
  (∀ts t. type_op Aw8updateBit ts t ⇔ ts = [Tword8array; Tint; Tbool] ∧ t = Ttup []) ∧
  (∀ts t. type_op CopyStrAw8 ts t ⇔ ts = [Tstring; Tint; Tint; Tword8array; Tint] ∧ t = Ttup []) ∧
  (∀ts t. type_op CopyAw8Str ts t ⇔ ts = [Tword8array; Tint; Tint] ∧ t = Tstring)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [type_op_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp []) >>
  metis_tac []
QED

Theorem prim_ffi_updates:
  ∀(s:'ffi ffi_state) f g.
    (s with ffi_state updated_by f).ffi_state = f s.ffi_state ∧
    (s with ffi_state updated_by f).oracle = s.oracle ∧
    (s with ffi_state updated_by f).io_events = s.io_events ∧
    (s with io_events updated_by g).io_events = g s.io_events ∧
    (s with io_events updated_by g).oracle = s.oracle ∧
    (s with io_events updated_by g).ffi_state = s.ffi_state
Proof
  simp []
QED

Theorem prim_ffi_equal:
  ∀(s:'ffi ffi_state) t.
    s = t ⇔ s.oracle = t.oracle ∧ s.ffi_state = t.ffi_state ∧ s.io_events = t.io_events
Proof
  simp [ffi_state_component_equality]
QED

Theorem prim_do_app:
  (∀s (t:'ffi ffi_state) a ty vs. do_app (s,t) (Arith a ty) vs =
    if EVERY (check_type ty) vs then
      (case do_arith a ty vs of
         NONE => NONE
       | SOME (INL exn) => SOME ((s,t), Rerr (Rraise exn))
       | SOME (INR res) => SOME ((s,t), Rval res))
    else NONE) ∧
  (∀s (t:'ffi ffi_state) a b vs. do_app (s,t) (FromTo a b) vs =
    case vs of
      [v] =>
        if check_type a v then
          (case do_conversion v a b of
             NONE => NONE
           | SOME (INL exn) => SOME ((s,t), Rerr (Rraise exn))
           | SOME (INR res) => SOME ((s,t), Rval res))
        else NONE
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) test ty vs. do_app (s,t) (Test test ty) vs =
    case vs of
      [v1; v2] =>
        (case do_test test ty v1 v2 of
           Eq_type_error => NONE
         | Eq_val b => SOME ((s,t), Rval (Boolv b)))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) PolyCompare vs =
    case vs of
      [v1; v2] =>
        (case do_compare v1 v2 of
           Cmp_type_error => NONE
         | Cmp_val n => SOME ((s,t), Rval (Litv (IntLit n))))
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem prim_do_app_bytes:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8subBit vs =
    case vs of
      [Loc b lnum; Litv (IntLit i)] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if 0 ≤ i ∧ i < 8 * &LENGTH ws then
               SOME ((s,t), Rval (Boolv ((EL (Num i DIV 8) ws) ' (Num i MOD 8))))
             else SOME ((s,t), Rerr (Rraise sub_exn_v))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8updateBit vs =
    case vs of
      [Loc b lnum; Litv (IntLit i); v] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if ¬(v = Boolv T ∨ v = Boolv F) then NONE
             else if 0 ≤ i ∧ i < 8 * &LENGTH ws then
               (case store_assign lnum
                       (W8array (LUPDATE (((Num i MOD 8) :+ (v = Boolv T)) (EL (Num i DIV 8) ws))
                                         (Num i DIV 8) ws)) s of
                  NONE => NONE
                | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
             else SOME ((s,t), Rerr (Rraise sub_exn_v))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyStrAw8 vs =
    case vs of
      [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len); Loc b dst; Litv (IntLit dstoff)] =>
        (case store_lookup dst s of
           SOME (W8array ws) =>
             (case copy_array (explode str,off) len (SOME (ws_to_chars ws,dstoff)) of
                NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
              | SOME cs =>
                  (case store_assign dst (W8array (chars_to_ws cs)) s of
                     SOME s' => SOME ((s',t), Rval (Conv NONE []))
                   | NONE => NONE))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyAw8Str vs =
    case vs of
      [Loc b src; Litv (IntLit off); Litv (IntLit len)] =>
        (case store_lookup src s of
           SOME (W8array ws) =>
             SOME ((s,t),
               case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME cs => Rval (Litv (StrLit (implode (ws_to_chars cs)))))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) n vs. do_app (s,t) (FFI n) vs =
    case vs of
      [Litv (StrLit conf); Loc b lnum] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             (case call_FFI t (ExtCall n) (MAP (n2w o ORD) (explode conf)) ws of
                FFI_return t' ws' =>
                  (case store_assign lnum (W8array ws') s of
                     SOME s' => SOME ((s',t'), Rval (Conv NONE []))
                   | NONE => NONE)
              | FFI_final outcome => SOME ((s,t), Rerr (Rabort (Rffi_error outcome))))
         | _ => NONE)
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem prim_evaluate_app:
  ∀(st:'ffi semanticPrimitives$state) env op es.
    (∃a ty. op = Arith a ty) ∨ (∃a b. op = FromTo a b) ∨ (∃test ty. op = Test test ty) ∨
    (∃n. op = FFI n) ∨
    MEM op [PolyCompare; Aw8subBit; Aw8updateBit; CopyStrAw8; CopyAw8Str] ⇒
    evaluate st env [App op es] =
    case evaluate st env (REVERSE es) of
      (st', Rval vs) =>
        (case do_app (st'.refs, st'.ffi) op (REVERSE vs) of
           NONE => (st', Rerr (Rabort Rtype_error))
         | SOME ((refs, ffi), r) =>
             (st' with <|refs := refs; ffi := ffi|>, list_result r))
    | res => res
Proof
  rw [Once evaluate_def] >>
  Cases_on ‘evaluate st env (REVERSE es)’ >>
  imp_res_tac evaluate_clock >>
  simp [fix_clock_def, semanticPrimitivesTheory.state_component_equality] >>
  Cases_on ‘r’ >> gvs []
QED
