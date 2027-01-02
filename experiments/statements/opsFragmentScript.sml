(* Project the collection, string, byte-array, equality and pointer-equality
   operators from CakeML's original theories. No upstream files are changed. *)
Theory opsFragment
Ancestors
  ast namespace typeSystem typeSysProps semanticPrimitives evaluate evaluateProps
  typeSoundInvariants typeSound
Libs
  preamble

Theorem ops_op_distinct:
  ALL_DISTINCT [
    Opref; Opderef; Opassign; Opapp;
    ListAppend;
    VfromList; Vsub; Vlength; CopyVecVec;
    Aalloc; AallocEmpty; Asub; Alength; Aupdate; CopyVecArr; CopyArrVec; CopyArrArr;
    Implode; Explode; Strsub; Strlen; Strcat; CopyStrStr; StrScanEq; StrScanNeq;
    Aw8alloc; Aw8sub; Aw8length; Aw8update; CopyAw8Aw8; Aw8ScanEq; Aw8ScanNeq;
    ConfigGC; Equality; PtrEq]
Proof
  simp []
QED

Theorem ops_type_op:
  (∀ts t. type_op Equality ts t ⇔ ∃a. ts = [a; a] ∧ t = Tbool) ∧
  (∀ts t. type_op PtrEq ts t ⇔ ∃a. ts = [a; a] ∧ t = Tbool) ∧
  (∀ts t. type_op ListAppend ts t ⇔ ∃a. ts = [Tlist a; Tlist a] ∧ t = Tlist a) ∧
  (∀ts t. type_op VfromList ts t ⇔ ∃a. ts = [Tlist a] ∧ t = Tvector a) ∧
  (∀ts t. type_op Vsub ts t ⇔ ts = [Tvector t; Tint]) ∧
  (∀ts t. type_op Vlength ts t ⇔ ∃a. ts = [Tvector a] ∧ t = Tint) ∧
  (∀ts t. type_op CopyVecVec ts t ⇔ ∃a. ts = [Tvector a; Tint; Tint] ∧ t = Tvector a) ∧
  (∀ts t. type_op Aalloc ts t ⇔ ∃a. ts = [Tint; a] ∧ t = Tarray a) ∧
  (∀ts t. type_op AallocEmpty ts t ⇔ ts = [Ttup []] ∧ ∃a. t = Tarray a) ∧
  (∀ts t. type_op Asub ts t ⇔ ts = [Tarray t; Tint]) ∧
  (∀ts t. type_op Alength ts t ⇔ ∃a. ts = [Tarray a] ∧ t = Tint) ∧
  (∀ts t. type_op Aupdate ts t ⇔ ∃a. ts = [Tarray a; Tint; a] ∧ t = Ttup []) ∧
  (∀ts t. type_op CopyVecArr ts t ⇔ ∃a. ts = [Tvector a; Tint; Tint; Tarray a; Tint] ∧ t = Ttup []) ∧
  (∀ts t. type_op CopyArrVec ts t ⇔ ∃a. ts = [Tarray a; Tint; Tint] ∧ t = Tvector a) ∧
  (∀ts t. type_op CopyArrArr ts t ⇔ ∃a. ts = [Tarray a; Tint; Tint; Tarray a; Tint] ∧ t = Ttup []) ∧
  (∀ts t. type_op Implode ts t ⇔ ts = [Tlist Tchar] ∧ t = Tstring) ∧
  (∀ts t. type_op Explode ts t ⇔ ts = [Tstring] ∧ t = Tlist Tchar) ∧
  (∀ts t. type_op Strsub ts t ⇔ ts = [Tstring; Tint] ∧ t = Tchar) ∧
  (∀ts t. type_op Strlen ts t ⇔ ts = [Tstring] ∧ t = Tint) ∧
  (∀ts t. type_op Strcat ts t ⇔ ts = [Tlist Tstring] ∧ t = Tstring) ∧
  (∀ts t. type_op CopyStrStr ts t ⇔ ts = [Tstring; Tint; Tint] ∧ t = Tstring) ∧
  (∀ts t. type_op StrScanEq ts t ⇔ ts = [Tint; Tint; Tchar; Tstring] ∧ t = Tint) ∧
  (∀ts t. type_op StrScanNeq ts t ⇔ ts = [Tint; Tint; Tchar; Tstring] ∧ t = Tint) ∧
  (∀ts t. type_op Aw8alloc ts t ⇔ ts = [Tint; Tword8] ∧ t = Tword8array) ∧
  (∀ts t. type_op Aw8sub ts t ⇔ ts = [Tword8array; Tint] ∧ t = Tword8) ∧
  (∀ts t. type_op Aw8length ts t ⇔ ts = [Tword8array] ∧ t = Tint) ∧
  (∀ts t. type_op Aw8update ts t ⇔ ts = [Tword8array; Tint; Tword8] ∧ t = Ttup []) ∧
  (∀ts t. type_op CopyAw8Aw8 ts t ⇔ ts = [Tword8array; Tint; Tint; Tword8array; Tint] ∧ t = Ttup []) ∧
  (∀ts t. type_op Aw8ScanEq ts t ⇔ ts = [Tint; Tint; Tword8; Tword8array] ∧ t = Tint) ∧
  (∀ts t. type_op Aw8ScanNeq ts t ⇔ ts = [Tint; Tint; Tword8; Tword8array] ∧ t = Tint) ∧
  (∀ts t. type_op ConfigGC ts t ⇔ ts = [Tint; Tint] ∧ t = Ttup [])
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [type_op_cases, Tlist_def, Tvector_def, Tarray_def] >>
  metis_tac []
QED

Theorem ops_do_app_misc:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) ListAppend vs =
    case vs of
      [x1; x2] =>
        (case (v_to_list x1, v_to_list x2) of
           (SOME xs, SOME ys) => SOME ((s,t), Rval (list_to_v (xs ++ ys)))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Equality vs =
    case vs of
      [v1; v2] =>
        (case do_eq v1 v2 of
           Eq_type_error => NONE
         | Eq_val b => SOME ((s,t), Rval (Boolv b)))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) ConfigGC vs =
    case vs of
      [Litv (IntLit i); Litv (IntLit j)] => SOME ((s,t), Rval (Conv NONE []))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) PtrEq vs = NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem ops_do_app_vec:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) VfromList vs =
    case vs of
      [v] => (case v_to_list v of SOME xs => SOME ((s,t), Rval (Vectorv xs)) | NONE => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Vsub vs =
    case vs of
      [Vectorv xs; Litv (IntLit i)] =>
        if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = Num (ABS (I i)) in
            if n ≥ LENGTH xs then SOME ((s,t), Rerr (Rraise sub_exn_v))
            else SOME ((s,t), Rval (EL n xs))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Vlength vs =
    case vs of
      [Vectorv xs] => SOME ((s,t), Rval (Litv (IntLit (&LENGTH xs))))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyVecVec vs =
    case vs of
      [Vectorv xs; Litv (IntLit off); Litv (IntLit len)] =>
        SOME ((s,t),
          case copy_array (xs,off) len NONE of
            NONE => Rerr (Rraise sub_exn_v)
          | SOME cs => Rval (Vectorv cs))
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem ops_do_app_arr:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aalloc vs =
    case vs of
      [Litv (IntLit n); v] =>
        if n < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s', lnum) = store_alloc (Varray (REPLICATE (Num (ABS (I n))) v)) s in
            SOME ((s',t), Rval (Loc T lnum))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) AallocEmpty vs =
    case vs of
      [Conv NONE []] =>
        let (s', lnum) = store_alloc (Varray []) s in
          SOME ((s',t), Rval (Loc T lnum))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Asub vs =
    case vs of
      [Loc b lnum; Litv (IntLit i)] =>
        (case store_lookup lnum s of
           SOME (Varray xs) =>
             if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
             else
               let n = Num (ABS (I i)) in
                 if n ≥ LENGTH xs then SOME ((s,t), Rerr (Rraise sub_exn_v))
                 else SOME ((s,t), Rval (EL n xs))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Alength vs =
    case vs of
      [Loc b n] =>
        (case store_lookup n s of
           SOME (Varray ws) => SOME ((s,t), Rval (Litv (IntLit (&LENGTH ws))))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aupdate vs =
    case vs of
      [Loc b lnum; Litv (IntLit i); v] =>
        (case store_lookup lnum s of
           SOME (Varray xs) =>
             if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
             else
               let n = Num (ABS (I i)) in
                 if n ≥ LENGTH xs then SOME ((s,t), Rerr (Rraise sub_exn_v))
                 else
                   (case store_assign lnum (Varray (LUPDATE v n xs)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyVecArr vs =
    case vs of
      [Vectorv xs; Litv (IntLit off); Litv (IntLit len); Loc b dst; Litv (IntLit dstoff)] =>
        (case store_lookup dst s of
           SOME (Varray ws) =>
             (case copy_array (xs,off) len (SOME (ws,dstoff)) of
                NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
              | SOME cs =>
                  (case store_assign dst (Varray cs) s of
                     SOME s' => SOME ((s',t), Rval (Conv NONE []))
                   | NONE => NONE))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyArrVec vs =
    case vs of
      [Loc b src; Litv (IntLit off); Litv (IntLit len)] =>
        (case store_lookup src s of
           SOME (Varray ws) =>
             SOME ((s,t),
               case copy_array (ws,off) len NONE of
                 NONE => Rerr (Rraise sub_exn_v)
               | SOME xs => Rval (Vectorv xs))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyArrArr vs =
    case vs of
      [Loc b1 src; Litv (IntLit off); Litv (IntLit len); Loc b2 dst; Litv (IntLit dstoff)] =>
        (case (store_lookup src s, store_lookup dst s) of
           (SOME (Varray ws), SOME (Varray ds)) =>
             (case copy_array (ws,off) len (SOME (ds,dstoff)) of
                NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
              | SOME cs =>
                  (case store_assign dst (Varray cs) s of
                     SOME s' => SOME ((s',t), Rval (Conv NONE []))
                   | NONE => NONE))
         | _ => NONE)
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem ops_do_app_str:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Implode vs =
    case vs of
      [v] => (case v_to_char_list v of SOME ls => SOME ((s,t), Rval (Litv (StrLit (implode ls)))) | NONE => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Explode vs =
    case vs of
      [Litv (StrLit str)] => SOME ((s,t), Rval (list_to_v (MAP (λc. Litv (Char c)) (explode str))))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Strsub vs =
    case vs of
      [Litv (StrLit str); Litv (IntLit i)] =>
        if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let n = Num (ABS (I i)) in
            if n ≥ strlen str then SOME ((s,t), Rerr (Rraise sub_exn_v))
            else SOME ((s,t), Rval (Litv (Char (EL n (explode str)))))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Strlen vs =
    case vs of
      [Litv (StrLit str)] => SOME ((s,t), Rval (Litv (IntLit (&strlen str))))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Strcat vs =
    case vs of
      [v] =>
        (case v_to_list v of
           SOME xs =>
             (case vs_to_string xs of
                SOME str => SOME ((s,t), Rval (Litv (StrLit str)))
              | NONE => NONE)
         | NONE => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyStrStr vs =
    case vs of
      [Litv (StrLit str); Litv (IntLit off); Litv (IntLit len)] =>
        SOME ((s,t),
          case copy_array (explode str, off) len NONE of
            NONE => Rerr (Rraise sub_exn_v)
          | SOME cs => Rval (Litv (StrLit (implode cs))))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) StrScanEq vs =
    case vs of
      [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)] =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_eq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) StrScanNeq vs =
    case vs of
      [Litv (IntLit start); Litv (IntLit end); Litv (Char c); Litv (StrLit str)] =>
        if 0 ≤ start ∧ start ≤ &strlen str ∧ 0 ≤ end ∧ end ≤ &strlen str then
          SOME ((s,t), Rval (Litv (IntLit (&scan_neq (Num start) (Num end) c str))))
        else SOME ((s,t), Rerr (Rraise sub_exn_v))
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem ops_do_app_w8:
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8alloc vs =
    case vs of
      [Litv (IntLit n); Litv (Word8 w)] =>
        if n < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
        else
          let (s', lnum) = store_alloc (W8array (REPLICATE (Num (ABS (I n))) w)) s in
            SOME ((s',t), Rval (Loc T lnum))
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8sub vs =
    case vs of
      [Loc b lnum; Litv (IntLit i)] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
             else
               let n = Num (ABS (I i)) in
                 if n ≥ LENGTH ws then SOME ((s,t), Rerr (Rraise sub_exn_v))
                 else SOME ((s,t), Rval (Litv (Word8 (EL n ws))))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8length vs =
    case vs of
      [Loc b n] =>
        (case store_lookup n s of
           SOME (W8array ws) => SOME ((s,t), Rval (Litv (IntLit (&LENGTH ws))))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8update vs =
    case vs of
      [Loc b lnum; Litv (IntLit i); Litv (Word8 w)] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if i < 0 then SOME ((s,t), Rerr (Rraise sub_exn_v))
             else
               let n = Num (ABS (I i)) in
                 if n ≥ LENGTH ws then SOME ((s,t), Rerr (Rraise sub_exn_v))
                 else
                   (case store_assign lnum (W8array (LUPDATE w n ws)) s of
                      NONE => NONE
                    | SOME s' => SOME ((s',t), Rval (Conv NONE [])))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) CopyAw8Aw8 vs =
    case vs of
      [Loc b1 src; Litv (IntLit off); Litv (IntLit len); Loc b2 dst; Litv (IntLit dstoff)] =>
        (case (store_lookup src s, store_lookup dst s) of
           (SOME (W8array ws), SOME (W8array ds)) =>
             (case copy_array (ws,off) len (SOME (ds,dstoff)) of
                NONE => SOME ((s,t), Rerr (Rraise sub_exn_v))
              | SOME cs =>
                  (case store_assign dst (W8array cs) s of
                     SOME s' => SOME ((s',t), Rval (Conv NONE []))
                   | NONE => NONE))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8ScanEq vs =
    case vs of
      [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc b lnum] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
               SOME ((s,t), Rval (Litv (IntLit
                 (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (λx. x = w) (DROP (Num start) (TAKE (Num end) ws)))))))))
             else SOME ((s,t), Rerr (Rraise sub_exn_v))
         | _ => NONE)
    | _ => NONE) ∧
  (∀s (t:'ffi ffi_state) vs. do_app (s,t) Aw8ScanNeq vs =
    case vs of
      [Litv (IntLit start); Litv (IntLit end); Litv (Word8 w); Loc b lnum] =>
        (case store_lookup lnum s of
           SOME (W8array ws) =>
             if 0 ≤ start ∧ start ≤ &LENGTH ws ∧ 0 ≤ end ∧ end ≤ &LENGTH ws then
               SOME ((s,t), Rval (Litv (IntLit
                 (&(if Num end ≤ Num start then Num end else Num start +
                    LENGTH (FST (SPLITP (λx. x ≠ w) (DROP (Num start) (TAKE (Num end) ws)))))))))
             else SOME ((s,t), Rerr (Rraise sub_exn_v))
         | _ => NONE)
    | _ => NONE)
Proof
  rpt conj_tac >> rpt gen_tac >>
  simp [Once do_app_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp [])
QED

Theorem ops_state_ptreq:
  ∀(s:'ffi semanticPrimitives$state) f.
    (s with ptr_eq_oracle updated_by f).ptr_eq_oracle = f s.ptr_eq_oracle ∧
    (s with ptr_eq_oracle updated_by f).refs = s.refs ∧
    (s with ptr_eq_oracle updated_by f).ffi = s.ffi ∧
    (s with ptr_eq_oracle updated_by f).next_type_stamp = s.next_type_stamp ∧
    (s with ptr_eq_oracle updated_by f).next_exn_stamp = s.next_exn_stamp ∧
    (s with ptr_eq_oracle updated_by f).clock = s.clock
Proof
  simp []
QED

Theorem ops_evaluate_ptreq:
  ∀(st:'ffi semanticPrimitives$state) env es. evaluate st env [App PtrEq es] =
    case evaluate st env (REVERSE es) of
      (st', Rval vs) =>
        (case REVERSE vs of
           [v1; v2] =>
             (case do_eq v1 v2 of
                Eq_type_error => (st', Rerr (Rabort Rtype_error))
              | Eq_val b =>
                  (st' with ptr_eq_oracle :=
                     (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
                   Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
         | _ => (st', Rerr (Rabort Rtype_error)))
    | res => res
Proof
  rw [Once evaluate_def] >>
  Cases_on ‘evaluate st env (REVERSE es)’ >>
  imp_res_tac evaluate_clock >>
  simp [fix_clock_def, semanticPrimitivesTheory.state_component_equality] >>
  Cases_on ‘r’ >> simp []
QED

Theorem ops_evaluate_app:
  ∀(st:'ffi semanticPrimitives$state) env op es.
    MEM op [ListAppend;
      VfromList; Vsub; Vlength; CopyVecVec;
      Aalloc; AallocEmpty; Asub; Alength; Aupdate; CopyVecArr; CopyArrVec; CopyArrArr;
      Implode; Explode; Strsub; Strlen; Strcat; CopyStrStr; StrScanEq; StrScanNeq;
      Aw8alloc; Aw8sub; Aw8length; Aw8update; CopyAw8Aw8; Aw8ScanEq; Aw8ScanNeq;
      ConfigGC; Equality] ⇒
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
