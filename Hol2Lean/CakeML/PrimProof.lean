import Hol2Lean.CakeML.OpsProof

/- Certificates for words, integer bit operations, arithmetic, comparisons,
   conversions, bit and byte-string operators, and foreign calls. -/
namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem divStep (m n : Nat) :
    (m + 1) / (n + 1) + (if (m + 1) % (n + 1) = 0 then 0 else 1) = m / (n + 1) + 1 := by
  rw [Nat.succ_div]
  by_cases h : n + 1 ∣ m + 1
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · have : ¬(m + 1) % (n + 1) = 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    simp [h,this]

theorem floorNeg (m n : Nat) : Int.negSucc (m / (n + 1)) =
    -Int.ofNat ((m + 1) / (n + 1)) + cond ((m + 1) % (n + 1) = 0) (Int.ofNat 0) (-Int.ofNat 1) := by
  have := divStep m n
  by_cases h : (m + 1) % (n + 1) = 0 <;> simp only [cond,h,ite_true,ite_false] at this ⊢ <;>
    simp only [Int.negSucc_eq,Int.ofNat_eq_natCast] <;> omega

theorem floorDiv (a b : Int) (h : ¬b = Int.ofNat 0) : a.fdiv b =
    cond (Int.ofNat 0 < b)
      (cond (Int.ofNat 0 ≤ a) (Int.ofNat (a.natAbs / b.natAbs))
        (-Int.ofNat ((-a).natAbs / b.natAbs) + cond ((-a).natAbs % b.natAbs = 0) (Int.ofNat 0) (-Int.ofNat 1)))
      (cond (Int.ofNat 0 ≤ a)
        (-Int.ofNat (a.natAbs / (-b).natAbs) + cond (a.natAbs % (-b).natAbs = 0) (Int.ofNat 0) (-Int.ofNat 1))
        (Int.ofNat ((-a).natAbs / (-b).natAbs))) := by
  have pos (n : Nat) : Int.ofNat 0 < Int.ofNat (n + 1) := Int.ofNat_lt.mpr (Nat.succ_pos n)
  have neg (n : Nat) : ¬Int.ofNat 0 < Int.negSucc n := nofun
  have nonneg (n : Nat) : Int.ofNat 0 ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
  have negative (n : Nat) : ¬Int.ofNat 0 ≤ Int.negSucc n := nofun
  rcases b with b | n
  · rcases b with _ | n
    · exact (h rfl).elim
    · rw [cond,ite_eq_left (pos n)]
      rcases a with a | m
      · rw [cond,ite_eq_left (nonneg a)]
        cases a
        · exact congrArg Int.ofNat (Nat.zero_div _).symm
        · rfl
      · rw [cond,ite_eq_right (negative m)]
        exact floorNeg m n
  · rw [cond,ite_eq_right (neg n)]
    rcases a with a | m
    · rw [cond,ite_eq_left (nonneg a)]
      rcases a with _ | m
      · simp [Int.fdiv,cond]
      · exact floorNeg m n
    · rw [cond,ite_eq_right (negative m)]
      rfl

theorem truncDiv (a b : Int) (h : ¬b = Int.ofNat 0) : a.tdiv b =
    cond (Int.ofNat 0 < b)
      (cond (Int.ofNat 0 ≤ a) (Int.ofNat (a.natAbs / b.natAbs)) (-Int.ofNat ((-a).natAbs / b.natAbs)))
      (cond (Int.ofNat 0 ≤ a) (-Int.ofNat (a.natAbs / (-b).natAbs)) (Int.ofNat ((-a).natAbs / (-b).natAbs))) := by
  have neg (n : Nat) : ¬Int.ofNat 0 < Int.negSucc n := nofun
  have nonneg (n : Nat) : Int.ofNat 0 ≤ Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le n)
  have negative (n : Nat) : ¬Int.ofNat 0 ≤ Int.negSucc n := nofun
  rcases b with b | n
  · rcases b with _ | n
    · exact (h rfl).elim
    · rw [cond,ite_eq_left (show Int.ofNat 0 < Int.ofNat (n + 1) from Int.ofNat_lt.mpr (Nat.succ_pos n))]
      rcases a with a | m
      · rw [cond,ite_eq_left (nonneg a)]; rfl
      · rw [cond,ite_eq_right (negative m)]; rfl
  · rw [cond,ite_eq_right (neg n)]
    rcases a with a | m
    · rw [cond,ite_eq_left (nonneg a)]; rfl
    · rw [cond,ite_eq_right (negative m)]; rfl

theorem checkNot (p : Prop) : checkProp (¬p) = !checkProp p := by
  by_cases h : p <;> simp [h]

theorem charInt (c : UInt8) : Words.charToWord c = Words.ofInt (Int.ofNat c.toNat) := by
  rw [Words.ofInt,ite_eq_right (by simp)]
  rfl

theorem bitBound (i : Int) (n : Nat) :
    (0 ≤ i ∧ i.natAbs / 8 < n) ↔ (Int.ofNat 0 ≤ i ∧ i < Int.ofNat 8 * Int.ofNat n) := by
  simp only [Int.ofNat_eq_natCast]
  omega

private def libraryProofs : List (String × String) := [
  ("bool_ITSELF_UNIQUE","intro x; cases x; rfl"),
  ("sum_INR_INL_11","simp [All,inRight]"),
  ("sum_sum_distinct","simp [All,inRight]"),
  ("sum_sum_INDUCT","intro P h x
  cases x with
  | inl a => exact h.1 a
  | inr b => exact h.2 b"),
  ("sum_sum_case_def",compute),
  ("arithmetic_MULT","exact ⟨Nat.zero_mul,Nat.succ_mul⟩"), ("arithmetic_GREATER_DEF",compute),
  ("arithmetic_EXP","exact ⟨fun _ => rfl,fun m n => Eq.trans (Nat.pow_succ m n) (Nat.mul_comm _ _)⟩"),
  ("arithmetic_ODD","refine ⟨propext ⟨fun h => ?_,False.elim⟩,fun n => propext ?_⟩
  · exact absurd (show 0 % 2 = 1 from h) (by decide)
  · show (n + 1) % 2 = 1 ↔ ¬n % 2 = 1
    omega"),
  ("arithmetic_DIVISION","intro n pos m
  have e := Nat.div_add_mod m n
  rw [Nat.mul_comm] at e
  exact ⟨e.symm,Nat.mod_lt _ pos⟩"),
  ("arithmetic_DIV_0","exact ⟨Nat.div_zero _,Nat.zero_div _⟩"),
  ("arithmetic_MOD_0","exact ⟨Nat.mod_zero _,Nat.zero_mod _⟩"),
  ("pred_set_UNIV_DEF","rfl"),
  ("pred_set_CARD_DEF","exact ⟨Words.cardEq (l := []) .nil (fun _ => iff_of_false nofun id),
    fun s h x => Words.cardInsert h x⟩"),
  ("integer_int_sub","intro a b; exact Int.sub_eq_add_neg"),
  ("integer_int_gt",compute),
  ("integer_int_ge",compute),
  ("integer_INT_MUL_CALCULATE","exact ⟨fun _ _ => rfl,fun _ _ => Int.neg_mul _ _,fun _ _ => Int.mul_neg _ _,Int.neg_neg⟩"),
  ("integer_int_exp","exact ⟨fun i => Int.pow_zero i,fun i n => Eq.trans (Int.pow_succ i n) (Int.mul_comm _ _)⟩"),
  ("integer_int_div","exact floorDiv"),
  ("integer_int_mod","intro a b _
  exact (Int.fmod_def a b).trans (congrArg (a - ·) (Int.mul_comm _ _))"),
  ("integer_int_quot","exact truncDiv"),
  ("integer_int_rem","intro a b _
  exact (Int.tmod_def a b).trans (congrArg (a - ·) (Int.mul_comm _ _))"),
  ("mlstring_mlstring_lt_inv_image","rfl"),
  ("mlstring_mlstring_le_thm",compute), ("mlstring_mlstring_gt_thm",compute), ("mlstring_mlstring_ge_thm",compute),
  ("mlstring_fast_lt_def","intro a b; exact iteCond _ _"), ("mlstring_fast_le_def","intro a b; exact iteCond _ _"),
  ("mlstring_fast_gt_def","intro a b; exact iteCond _ _"), ("mlstring_fast_ge_def","intro a b; exact iteCond _ _"),
  ("fcp_dimindex_def","exact Words.dimensionEq _"),
  ("fcp_index_one","exact Words.sizeUnit"),
  ("fcp_index_bit0","by_cases h : finite (univ (A := a0))
  · exact (Words.sizeTwice h).trans (ite_eq_left h).symm
  · exact (Words.sizeInfinite fun f => h (Words.finiteTwice.mp f)).trans (ite_eq_right h).symm"),
  ("fcp_finite_bit0","exact propext Words.finiteTwice"),
  ("fcp_CART_EQ","intro x y; exact propext (Words.cartEq x y)"),
  ("fcp_FCP_BETA","intro i h; exact Words.componentTabulate _ h"),
  ("fcp_FCP_UPDATE_def","intro i v
  funext x
  simp only [Words.setComponent,iteCond]"),
  ("bit_MOD_2EXP_def",compute), ("bit_DIV_2EXP_def",compute), ("bit_BITS_def",compute),
  ("bit_BIT_def",compute), ("bit_SBIT_def",compute), ("sum_num_SUM_def",compute),
  ("words_w2n_def","exact Words.toNatEq"),
  ("words_word_asr_def","intro w n
  simp only [Words.shiftSigned,iteCond]; rfl"),
  ("integer_word_i2w_def","intro i; exact iteCond _ _"),
  ("int_not_def",compute),
  ("bits_of_num_def","intro n
  rw [Words.natProps,Words.natBits]
  by_cases h : n = 0
  · simp [h,cond,Words.props]
  · simp [h,cond,Words.props,Words.natProps,odd,bit2]
    rfl"),
  ("bits_of_int_def","intro i
  by_cases h : i < 0
  · have h' : i < Int.ofNat Nat.zero := h
    simp [Words.intProps,Words.intBits,h,h',cond,Words.natProps,Words.props]
  · have h' : ¬i < Int.ofNat Nat.zero := h
    simp [Words.intProps,Words.intBits,h,h',cond,Words.natProps]"),
  ("num_of_bits_def","refine ⟨rfl,fun l => ?_,fun l => ?_⟩
  · simp only [Words.propsNat,Words.bools,List.map_cons,checkPropFalse]; rfl
  · simp only [Words.propsNat,Words.bools,List.map_cons,checkPropTrue]; rfl"),
  ("int_of_bits_def","intro l b
  have flip : Words.bools (l.map Not) = (Words.bools l).map (!·) := by
    simp [Words.bools,checkNot,Function.comp_def]
  rw [Words.propsInt,Words.bitsInt,iteCond]
  simp only [checkPropIff,← flip]; rfl"),
  ("bits_bitwise_def","repeat' apply And.intro
  all_goals
    simp only [All]
    intros
    rw [Words.zipBits]
    try rfl"),
  ("int_bitwise_def",compute),
  ("int_and_def","funext i j
  exact Words.bitwiseEq (fun a b => by cases a <;> cases b <;> simp) i j"),
  ("int_or_def","funext i j
  exact Words.bitwiseEq (fun a b => by cases a <;> cases b <;> simp) i j"),
  ("int_xor_def","funext i j
  exact Words.bitwiseEq (fun a b => by cases a <;> cases b <;> simp) i j"),
  ("int_shift_def","intro i n; exact iteCond _ _")] ++
  (["dimword","n2w","word_2comp","word_add","word_sub","word_and","word_or","word_xor","word_msb","word_lsl",
    "word_lsr","word_ror"].map fun n => ("words_" ++ n ++ "_def",compute)) ++
  [("mlstring_char_to_word8_def",compute), ("mlstring_word8_to_char_def",compute)]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [primLibrary, primWords, primBits] do
    Statements.proveAll x T libraryProofs

private def enumProofs (d : Datatype) : List (String × String) :=
  (d.hol ++ "_distinct","repeat' apply And.intro
  all_goals exact nofun") :: d.proofs

private def syntaxProofs : List (String × String) :=
  [("prim_op_injective","simp [All]"), ("prim_op_distinct","simp [All]"),
   ("word_size_case_def",compute), ("prim_type_case_def",compute),
   ("supported_test_def","repeat' apply And.intro
  all_goals
    try simp only [All]
    intros
    first | rfl | (cases ‹Prim› <;> (try cases ‹WordSize›) <;> simp [testable,holds,listSet])"),
   ("supported_arith_def","refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    cases _v0 <;> (try cases ‹Rounding›) <;> (try cases ‹Shift›) <;>
      simp [arity?,holds,listSet,cond,bit1,bit2]"),
   ("supported_conversion_def","repeat' apply And.intro
  all_goals first | rfl | (cases ‹Prim› <;> rfl)"),
   ("prim_type_op",compute),
   ("call_FFI_def","intro t ch conf ws
  simp only [callForeign,iteCond]
  cases t.oracle ch t.data conf ws <;> rfl"),
   ("prim_ffi_updates",compute),
   ("prim_ffi_equal","rintro ⟨a,b,c⟩ ⟨d,e,f⟩; simp")] ++
  enumProofs ⟨"shift","Shift","shiftCase",4⟩ ++ enumProofs ⟨"div_round","Rounding","roundingCase",2⟩ ++
  enumProofs ⟨"opb","Order","orderCase",4⟩ ++ Datatype.proofs ⟨"arith","Arith","arithCase",14⟩ ++
  Datatype.proofs ⟨"test","Test","",3⟩ ++ enumProofs ⟨"ffi_outcome","Outcome","",2⟩ ++
  enumProofs ⟨"shmem_op","SharedOp","",2⟩ ++ Datatype.proofs ⟨"ffiname","Channel","",2⟩ ++
  Datatype.proofs ⟨"oracle_result","Answer","answerCase",2⟩ ++ Datatype.proofs ⟨"ffi_result","Reply","replyCase",2⟩ ++
  Datatype.proofs ⟨"io_event","Event","",1⟩ ++ Datatype.proofs ⟨"final_event","FinalEvent","",1⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [primSyntax, primTyping, primForeign] do
    Statements.proveAll x T syntaxProofs

private def runtimeProofs : List (String × String) := [
  ("fix_NaN_def","intro w
  simp only [fixNaN,iteCond,checkPropIff]; rfl"),
  ("fp_cmp_def","intro o; cases o <;> rfl"),
  ("chr_exn_v_def","rfl"), ("div_exn_v_def","rfl"),
  ("compare_int_def","intro a b
  simp only [compareInt,iteCond]; rfl"),
  ("compare_lit_def","repeat' apply And.intro
  all_goals first | rfl | (simp only [compareLit,iteCond]; rfl)"),
  ("compare_stamp_def","repeat' apply And.intro
  all_goals first | rfl | (simp only [compareStamp,iteCond]; done) | (simp only [compareStamp,iteCond]; rfl)"),
  ("do_compare_def","repeat' apply And.intro
  all_goals
    try simp only [All]
    intros
    first
    | rfl
    | (simp only [compareVal,iteCond,checkPropIff,List.isEmpty_iff] <;> rfl)
    | (rw [compareVals.eq_def]; try dsimp only
       split <;> rename_i e <;> simp only [e,cmpResultCase,iteCond] <;> rfl)"),
  ("ws_to_chars_def",compute),
  ("chars_to_ws_def","intro cs
  exact congrArg (List.map · cs) (funext charInt)"),
  ("shift8_lookup_def","intro s; cases s <;> rfl"),
  ("shift64_lookup_def","intro s; cases s <;> rfl"),
  ("str_cmp_def","repeat' apply And.intro
  all_goals simp only [strOrder,cond,ite_true,ite_false]; rfl"),
  ("do_test_def","refine ⟨?_,?_,?_⟩
  · intro p v w
    simp only [doTest,checkTest,iteCond,← checkEqSpec]
    by_cases f : p = .float64
    · subst f
      by_cases h : checkPrim .float64 v ∧ checkPrim .float64 w <;> simp [h,cond,ofOptBool,checkPropIff]
    · by_cases h : checkPrim p v ∧ checkPrim p w <;> simp [h,f,cond,ofOptBool,checkPropIff]
  · intro o p v w
    cases p <;> cases v <;> cases w <;> try rfl
    all_goals first
    | (cases ‹Literal› <;> rfl)
    | rename_i a b
      cases a <;> cases b <;> (try cases ‹WordSize›) <;> first
        | rfl
        | (simp only [doTest,checkTest,testLit,ofOptBool,decide_eq_true_eq,checkPropIff] <;> first
            | rfl
            | (change _ = EqResult.val (strOrder _ o _ _); simp only [strOrder,cond,ite_true,ite_false]))
  · intro o p v w
    cases p <;> cases v <;> cases w <;> try rfl
    all_goals first
    | (cases ‹Literal› <;> rfl)
    | rename_i a b
      cases a <;> cases b <;> (try cases ‹WordSize›) <;> first
        | rfl
        | (simp only [doTest,checkTest,testLit,ofOptBool,decide_eq_true_eq,checkPropIff] <;> first
            | rfl
            | (change _ = EqResult.val (strOrder _ o _ _); simp only [strOrder,cond,ite_true,ite_false]))"),
  ("do_arith_def","refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> cases _v0 <;>
    (try cases ‹Rounding›) <;> (try cases ‹Shift›) <;>
    rcases _v1 with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩ <;>
    first
    | rfl
    | (simp only [doArith,intArith,iteCond,List.map_cons,List.map_nil,pairCase,arithCase,listCase,roundingCase];
       by_cases z : theInt b = 0 <;> simp [z,cond] <;> rfl)
    | (simp only [doArith,iteCond,asBoolEq]; rfl)
    | (simp only [doArith,pairCase,arithCase,listCase]
       by_cases h : a = yes
       · cases h; simp [asBoolYes,theBool,boolV,cond,inRight]
       · simp [show ¬asBool a = some true from fun e => h ((asBoolEq a true).mp e),h,theBool,boolV,cond,inRight])"),
  ("do_conversion_def","repeat' apply And.intro
  all_goals first
    | rfl
    | (simp only [doConvert,iteCond]; rfl)
    | (cases ‹Prim› <;> first | rfl | (cases ‹WordSize› <;> rfl))
    | (cases _v3 <;> cases _v4 <;> rfl)")] ++
  (["dest_Litv","the_Litv_IntLit","the_Litv_Word8","the_Litv_Word64","the_Litv_Float64","the_Litv_Char",
    "the_Boolv","num_cmp","int_cmp"].map fun n => (n ++ "_def",compute)) ++
  enumProofs ⟨"rounding","FloatRounding","",4⟩ ++ Datatype.proofs ⟨"cmp_result","CmpResult","cmpResultCase",2⟩

private def applicationProofs : List (String × String) := [
  ("prim_do_app","refine ⟨?_,?_,?_,?_⟩
  · intro s t o p vs
    simp only [doApp,iteCond]
    cases doArith o p vs with
    | none => rfl
    | some r => cases r <;> rfl
  · intro s t p q vs
    rcases vs with _ | ⟨v,_ | _⟩ <;> try rfl
    simp only [doApp,listCase,iteCond]
    cases doConvert v p q with
    | none => rfl
    | some r => cases r <;> rfl
  · intro s t o p vs
    rcases vs with _ | ⟨v,_ | ⟨w,_ | _⟩⟩ <;> try rfl
    simp only [doApp,listCase,doTest]
    cases checkTest o p v w with
    | none => rfl
    | some b => cases b <;> simp [ofOptBool,eqResultCase,boolV,cond]
  · intro s t vs
    rcases vs with _ | ⟨v,_ | ⟨w,_ | _⟩⟩ <;> try rfl
    simp only [doApp,listCase]
    cases compareVal v w <;> rfl"),
  ("prim_do_app_bytes","refine ⟨?_,?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    cases r2 <;> try rfl
    simp only [doApp,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase]
    by_cases h : 0 ≤ i ∧ i.natAbs / 8 < ws.length
    · refine Eq.trans ?_ (ite_eq_left ((bitBound i ws.length).mp h)).symm
      rw [dite_eq_left h]
      simp only [iteCond,checkPropIff,← elValid h.2]; rfl
    · refine Eq.trans ?_ (ite_eq_right (fun b => h ((bitBound i ws.length).mpr b))).symm
      rw [dite_eq_right h]; rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    rcases r2 with _ | ⟨v,r3⟩ <;> try rfl
    cases r3 <;> try rfl
    simp only [doApp,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try (cases asBool v <;> rfl)
    rename_i ws
    simp only [optionCase,cellCase]
    have bools : (v = boolV True ∨ v = boolV False) ↔ ∃ b, asBool v = some b := by
      have t := asBoolEq v true
      have f := asBoolEq v false
      simp only [ite_true,Bool.false_eq_true,ite_false] at t f
      simp only [boolV,cond,ite_true,ite_false,← t,← f]
      rcases asBool v with _|_|_ <;> simp
    cases hb : asBool v with
    | none =>
      refine Eq.trans ?_ (ite_eq_left (fun e => ?_)).symm
      · rfl
      · obtain ⟨b,e⟩ := bools.mp e
        cases hb.symm.trans e
    | some b =>
      refine Eq.trans ?_ (ite_eq_right (not_not_intro (bools.mpr ⟨b,hb⟩))).symm
      have bit : (b = true) = (v = boolV True) := by
        have t := asBoolEq v true
        simp only [ite_true] at t
        simp only [boolV,cond,ite_true,← t,hb]
        cases b <;> simp
      by_cases h : 0 ≤ i ∧ i.natAbs / 8 < ws.length
      · refine Eq.trans ?_ (ite_eq_left ((bitBound i ws.length).mp h)).symm
        dsimp only
        rw [dite_eq_left h]
        simp only [← elValid h.2,bit,writeBytesEq]
        change _ = optionCase (assign k (.bytes (lupdate (Words.setComponent (i.natAbs % 8) (v = boolV True)
          (el (i.natAbs / 8) ws)) (i.natAbs / 8) ws)) s) _ _
        generalize assign k _ s = out
        cases out <;> rfl
      · refine Eq.trans ?_ (ite_eq_right (fun b => h ((bitBound i ws.length).mpr b))).symm
        dsimp only
        rw [dite_eq_right h]; rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i str
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i off
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i len
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    rename_i _ dst
    rcases r4 with _ | ⟨v5,r5⟩ <;> try rfl
    cases v5 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i dstoff
    cases r5 <;> try rfl
    simp only [doApp,listCase,valueCase,litCase]
    cases CakeML.lookup dst s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase,writeBytesEq]
    change _ = optionCase (copyArray (str.bytes,off) len (some (ws.map Words.wordToChar,dstoff))) _ _
    cases copyArray (str.bytes,off) len (some (ws.map Words.wordToChar,dstoff)) with
    | none => rfl
    | some cs =>
      dsimp only
      change _ = optionCase (assign dst (.bytes (cs.map Words.charToWord)) s) _ _
      cases assign dst (.bytes (cs.map Words.charToWord)) s <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ src
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i off
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i len
    cases r3 <;> try rfl
    simp only [doApp,listCase,valueCase,litCase]
    cases CakeML.lookup src s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase]
    cases copyArray (ws,off) len none <;> rfl
  · intro s t name vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i conf
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    rename_i _ k
    cases r2 <;> try rfl
    simp only [doApp,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase,writeBytesEq]
    change _ = replyCase (callForeign t (.external name) (conf.bytes.map Words.charToWord) ws) _ _
    cases callForeign t (.external name) (conf.bytes.map Words.charToWord) ws with
    | final e => rfl
    | back u us =>
      dsimp only
      change _ = optionCase (assign k (.bytes us) s) _ _
      cases assign k (.bytes us) s <;> rfl"),
  ("prim_evaluate_app","intro s env op es mem
  have notCall : op ≠ .call := by rintro rfl; simp [Exists,holds,listSet] at mem
  have notPtrEq : op ≠ .ptrEq := by rintro rfl; simp [Exists,holds,listSet] at mem
  rw [single,evalApp]
  rcases h : evaluate s env es.reverse with ⟨mid,vs|err⟩
  · simp only [dispatch,notCall,notPtrEq,ite_false,applyOp,pairCase,resultCase]
    rcases hr : doApp (mid.refs,mid.ffi) op vs.reverse with _|⟨⟨_,_⟩,_⟩ <;> rfl
  · rfl")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [primRuntime, primEvaluation] do
    Statements.proveAll x T (runtimeProofs ++ applicationProofs)

end Hol2Lean.CakeML.Ref.Article.Facts
