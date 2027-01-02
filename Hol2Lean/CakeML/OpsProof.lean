import Hol2Lean.CakeML.OpenSound

/- Library, syntax, typing, run-time, evaluation and soundness certificates for
   collection, string, core byte-array, equality, pointer-equality and GC operators. -/
namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem intNatAbsSpec (i : Int) :
    i.natAbs = Lib.choose (fun n => cond (Int.ofNat 0 ≤ i) (i = Int.ofNat n) (i = -Int.ofNat n)) := by
  let P : Nat → Prop := fun n => cond (Int.ofNat 0 ≤ i) (i = Int.ofNat n) (i = -Int.ofNat n)
  have hP : P i.natAbs := by
    cases i with
    | ofNat k =>
      have h0 : Int.ofNat 0 ≤ Int.ofNat k := Int.ofNat_le.mpr (Nat.zero_le k)
      simp only [P,cond,h0,ite_true]; rfl
    | negSucc k =>
      have neg : ¬(Int.ofNat 0 ≤ Int.negSucc k) := Int.not_le.mpr (Int.negSucc_lt_zero k)
      simp only [P,cond,neg,ite_false]; rfl
  have uniq : ∀ n, P n → n = i.natAbs := by
    intro n hn
    cases i with
    | ofNat k =>
      have h0 : Int.ofNat 0 ≤ Int.ofNat k := Int.ofNat_le.mpr (Nat.zero_le k)
      simp only [P,cond,h0,ite_true] at hn
      exact (Int.ofNat.inj hn).symm
    | negSucc k =>
      have neg : ¬(Int.ofNat 0 ≤ Int.negSucc k) := Int.not_le.mpr (Int.negSucc_lt_zero k)
      simp only [P,cond,neg,ite_false] at hn
      cases n with
      | zero => cases hn
      | succ m => exact congrArg Nat.succ (Int.negSucc.inj hn).symm
  exact (uniq _ (Classical.epsilon_spec ⟨i.natAbs,hP⟩)).symm

theorem elValid [Nonempty A] : ∀ {xs : List A} {n : Nat} (h : n < xs.length), Lib.el n xs = xs[n]'h
  | [], _, h => by simp at h
  | _::_, 0, _ => rfl
  | _::xs, n+1, h => by
    have h' : n < xs.length := by simp at h; omega
    simpa only [Lib.el,List.tail_cons,List.getElem_cons_succ] using elValid h'

theorem indexBranch [Nonempty A] (xs : List A) (i : Int) (f : A → B) (err : B) :
    (if i < 0 then err else if h : i.natAbs < xs.length then f xs[i.natAbs] else err) =
    cond (i < Int.ofNat 0) err
      (letIn (fun n => cond (n ≥ xs.length) err (f (Lib.el n xs))) (absInt (id i)).natAbs) := by
  change _ = cond (i < 0) err (cond (i.natAbs ≥ xs.length) err (f (Lib.el i.natAbs xs)))
  by_cases neg : i < 0
  · simp [neg,cond]
  · by_cases lt : i.natAbs < xs.length
    · have nge : ¬(i.natAbs ≥ xs.length) := by omega
      simp [neg,lt,nge,cond,elValid lt]
    · have ge : i.natAbs ≥ xs.length := by omega
      simp [neg,lt,ge,cond]

theorem updateBranch (i : Int) (n : Nat) (o : Option (Memory Val)) (s : Memory Val) (t : Foreign α) :
    (if i < 0 then some ((s,t),Result.err (Err.raise (subscriptExn (E := Expr))))
     else if i.natAbs ≥ n then some ((s,t),Result.err (Err.raise (subscriptExn (E := Expr))))
     else match o with
       | none => none
       | some store => some ((store,t),Result.val (Value.con (E := Expr) none []))) =
    cond (i < Int.ofNat 0) (some ((s,t),failure (Err.raise (subscriptExn (E := Expr)))))
      (letIn (fun k => cond (k ≥ n) (some ((s,t),failure (Err.raise (subscriptExn (E := Expr)))))
        (optionCase o none fun store => some ((store,t),Result.val (Value.con (E := Expr) none []))))
        (absInt (id i)).natAbs) := by
  cases o <;> simp only [iteCond,letIn,optionCase] <;> rfl

private def libraryProofs : List (String × String) := [
  ("combin_UPDATE_def","exact fun _ _ => rfl"),
  ("arithmetic_GREATER_EQ","intro a b
  exact propext Iff.rfl"),
  ("list_TAKE_def","constructor
  · intro n; simp
  · intro n x xs
    cases n with
    | zero => simp [cond]
    | succ n => simp [cond,bit1,Nat.succ_sub_one]"),
  ("list_DROP_def","constructor
  · intro n; simp
  · intro n x xs
    cases n with
    | zero => simp [cond]
    | succ n => simp [cond,bit1,Nat.succ_sub_one]"),
  ("rich_list_SPLITP",compute),
  ("integer_int_cases","intro i
  cases i with
  | ofNat n => exact .inl ⟨n,rfl⟩
  | negSucc n => exact .inr ⟨n+1,Nat.succ_ne_zero n,rfl⟩"),
  ("integer_INT_INJ","intro a b
  exact propext ⟨Int.ofNat.inj,congrArg Int.ofNat⟩"),
  ("integer_int_eq_calculate","intro a b
  constructor <;> (apply propext; cases a <;> cases b <;> simp <;> omega)"),
  ("integer_INT_LT_CALCULATE","intro a b
  refine ⟨?_,?_,?_,?_⟩
  · apply propext; exact Int.ofNat_lt
  · apply propext; simp only [Int.ofNat_eq_natCast]
    exact ⟨fun h => by change b < a; omega,fun h => by change b < a at h; omega⟩
  · apply propext; simp only [Int.ofNat_eq_natCast,Nat.zero_eq]
    cases a <;> cases b <;> simp <;> omega
  · apply propext; simp only [Int.ofNat_eq_natCast]
    exact ⟨fun h => by omega,False.elim⟩"),
  ("integer_INT_LE_LT","intro a b
  apply propext
  constructor <;> intro h <;> omega"),
  ("integer_INT_ADD_CALCULATE","intro i a b
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · show (0 : Int) + i = i; omega
  · show i + 0 = i; omega
  · show (a : Int) + b = ↑(a + b); omega
  · show (a : Int) + -(b : Int) = cond (b ≤ a) ↑(a - b) (-↑(b - a))
    by_cases h : b ≤ a <;> simp [cond,h] <;> omega
  · show -(a : Int) + (b : Int) = cond (a ≤ b) ↑(b - a) (-↑(a - b))
    by_cases h : a ≤ b <;> simp [cond,h] <;> omega
  · show -(a : Int) + -(b : Int) = -↑(a + b); omega"),
  ("integer_INT_ABS","intro i
  rw [absIntEq,iteCond]; rfl"),
  ("integer_Num","exact intNatAbsSpec"),
  ("mlstring_LENGTH_explode","rfl"),
  ("mlstring_strcat_thm","rfl"),
  ("mlstring_scan_eq_def","intro start stop c s
  rw [scanEq,iteCond,splitPEq (q := fun x => x = c) (fun x => beq_iff_eq)]; rfl"),
  ("mlstring_scan_neq_def","intro start stop c s
  rw [scanNeq,iteCond,splitPEq (q := fun x => x ≠ c) (fun x => bne_iff_ne)]; rfl"),
  ("misc_shift_seq_def",compute)]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [opsLibrary] do
    Statements.proveAll x T libraryProofs

private def syntaxTypingProofs : List (String × String) := [
  ("ops_op_distinct","decide"),
  ("ops_type_op",compute)]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [opsSyntax, opsTyping] do
    Statements.proveAll x T syntaxTypingProofs

private def runtimeProofs : List (String × String) := [
  ("sub_exn_v_def","rfl"),
  ("list_to_v_def",compute),
  ("v_to_char_list_def","refine ⟨?_,?_,?_⟩
  · intro tag
    rw [toCharList,iteCond]; rfl
  · intro w tag ch
    rw [toCharList,iteCond]
    cases toCharList w <;> rfl
  · repeat' apply And.intro
    all_goals simp only [All]; intros; rfl"),
  ("vs_to_string_def","refine ⟨rfl,?_,?_⟩
  · intro vs s
    rw [vsToString]
    cases vsToString vs <;> rfl
  · repeat' apply And.intro
    all_goals simp only [All]; intros; rfl"),
  ("copy_array_def","intro src off len dst
  rw [copyArray,iteCond]
  change cond (off < 0 ∨ len < 0 ∨ src.length < (off + len).natAbs) _ _ =
    cond (off < 0 ∨ len < 0 ∨ src.length < (off + len).natAbs) _ _
  by_cases h : off < 0 ∨ len < 0 ∨ src.length < (off + len).natAbs
  · rw [cond,ite_eq_left h,cond,ite_eq_left h]
  · rw [cond,ite_eq_right h,cond,ite_eq_right h]
    rcases dst with _|⟨ds,dstoff⟩ <;> try rfl
    simp only [letIn,optionCase,pairCase,iteCond]; rfl"),
  ("ctor_same_type_def","intro a b
  cases a <;> cases b <;> rfl"),
  ("do_eq_def","repeat' apply And.intro
  all_goals
    try simp only [All]
    intros
    first | rfl | (rw [doEqList]; cases doEq _ _ <;> rfl)"),
  ("ops_do_app_misc","refine ⟨?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v1,_|⟨v2,_|_⟩⟩ <;> try rfl
    simp only [doApp,doTyped,listCase,pairCase]
    cases toList v1 <;> cases toList v2 <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,_|⟨v2,_|_⟩⟩ <;> try rfl
    simp only [doApp,doTyped,listCase,← checkEqSpec]
    cases checkEq v1 v2 with
    | none => rfl
    | some b => cases b <;> simp [ofOptBool,eqResultCase,boolV,cond]
  · intro s t vs
    rcases vs with _ | ⟨v1,rest⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases rest with _ | ⟨v2,tail⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    cases tail <;> rfl
  · intro s t vs; rfl"),
  ("ops_do_app_vec","refine ⟨?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases r1 <;> try rfl
    simp only [doApp,doTyped,listCase]
    cases toList v <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i xs
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    exact indexBranch xs i (fun v => some ((s,t),.val v)) (some ((s,t),failure (.raise subscriptExn)))
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    cases r1 <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i xs
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i off
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i len
    cases r3 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases copyArray (xs,off) len none <;> rfl"),
  ("ops_do_app_arr","refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i n
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,iteCond,letIn,uncurry]; rfl
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    rename_i o xs
    cases o <;> try rfl
    cases xs <;> try rfl
    cases r1 <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i xs
    exact indexBranch xs i (fun v => some ((s,t),.val v)) (some ((s,t),failure (.raise subscriptExn)))
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    rename_i _ k
    cases r1 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases r3 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i xs
    simp only [optionCase,cellCase,writeArrayEq]
    exact updateBranch i xs.length (assign k (.array (lupdate v3 i.natAbs xs)) s) s t
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i xs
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
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup dst s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase]
    cases copyArray (xs,off) len (some (ws,dstoff)) with
    | none => rfl
    | some cs => simp only [optionCase,writeArrayEq]; cases assign dst (.array cs) s <;> rfl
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
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup src s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase]
    cases copyArray (ws,off) len none <;> rfl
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
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    rename_i _ dst
    rcases r4 with _ | ⟨v5,r5⟩ <;> try rfl
    cases v5 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i dstoff
    cases r5 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,pairCase]
    cases CakeML.lookup src s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    cases CakeML.lookup dst s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws ds
    simp only [optionCase,cellCase]
    cases copyArray (ws,off) len (some (ds,dstoff)) with
    | none => rfl
    | some cs => simp only [optionCase,writeArrayEq]; cases assign dst (.array cs) s <;> rfl"),
  ("ops_do_app_str","refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases r1 <;> try rfl
    simp only [doApp,doTyped,listCase]
    cases toCharList v <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    cases ‹Literal› <;> try rfl
    cases r1 <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i str
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,strlen]
    exact indexBranch str.bytes i (fun c => some ((s,t),Result.val (Value.lit (Literal.char c)))) (some ((s,t),failure (.raise subscriptExn)))
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    cases ‹Literal› <;> try rfl
    cases r1 <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases r1 <;> try rfl
    simp only [doApp,doTyped,listCase,optionCase]
    cases toList v with
    | none => rfl
    | some xs => dsimp only; cases vsToString xs <;> rfl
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
    cases r3 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases copyArray (str.bytes,off) len none <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    cases ‹Literal› <;> try rfl
    cases r4 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,iteCond]; rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    cases ‹Literal› <;> try rfl
    cases r4 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,iteCond]; rfl"),
  ("ops_do_app_w8","refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,iteCond,letIn,uncurry]; rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    cases r2 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    exact indexBranch ws i (fun w => some ((s,t),Result.val (Value.lit (Literal.word8 w)))) (some ((s,t),failure (.raise subscriptExn)))
  · intro s t vs
    rcases vs with _ | ⟨v,r1⟩ <;> try rfl
    cases v <;> try rfl
    rename_i _ k
    cases r1 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    rename_i _ k
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i i
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i w
    cases r3 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase,writeBytesEq]
    exact updateBranch i ws.length (assign k (.bytes (lupdate w i.natAbs ws)) s) s t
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
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    rename_i _ dst
    rcases r4 with _ | ⟨v5,r5⟩ <;> try rfl
    cases v5 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i dstoff
    cases r5 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase,pairCase]
    cases CakeML.lookup src s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    cases CakeML.lookup dst s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws ds
    simp only [optionCase,cellCase]
    cases copyArray (ws,off) len (some (ds,dstoff)) with
    | none => rfl
    | some cs => simp only [optionCase,writeBytesEq]; cases assign dst (.bytes cs) s <;> rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i start
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i stop
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i w
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    rename_i _ k
    cases r4 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase,iteCond,splitPEq (q := fun x => x = w) (fun x => checkPropIff (x = w))]
    rfl
  · intro s t vs
    rcases vs with _ | ⟨v1,r1⟩ <;> try rfl
    cases v1 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i start
    rcases r1 with _ | ⟨v2,r2⟩ <;> try rfl
    cases v2 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i stop
    rcases r2 with _ | ⟨v3,r3⟩ <;> try rfl
    cases v3 <;> try rfl
    cases ‹Literal› <;> try rfl
    rename_i w
    rcases r3 with _ | ⟨v4,r4⟩ <;> try rfl
    cases v4 <;> try rfl
    rename_i _ k
    cases r4 <;> try rfl
    simp only [doApp,doTyped,listCase,valueCase,litCase]
    cases CakeML.lookup k s <;> try rfl
    cases ‹Cell Val› <;> try rfl
    rename_i ws
    simp only [optionCase,cellCase,iteCond,splitPEq (q := fun x => x ≠ w) (fun x => checkPropIff (x ≠ w))]
    rfl"),
  ("ops_state_ptreq","intro s f
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  funext i j
  exact propext (@decide_eq_true_iff _ (Classical.propDecidable _))"),
  ("eq_result_nchotomy","intro x
  cases x with
  | val b => exact .inl ⟨b,rfl⟩
  | typeError => exact .inr rfl")] ++
  Datatype.proofs ⟨"eq_result","EqResult","eqResultCase",2⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [opsRuntime] do
    Statements.proveAll x T runtimeProofs

private def evalSoundProofs : List (String × String) := [
  ("ops_evaluate_ptreq","intro s env es
  rw [single,evalApp]
  rcases h : evaluate s env es.reverse with ⟨mid,vs|err⟩ <;> try rfl
  simp only [dispatch,reduceCtorEq,ite_false,ite_true,pairCase,resultCase,listCase]
  rcases vs.reverse with _ | ⟨v1,_|⟨v2,_|_⟩⟩ <;> try rfl
  simp only [listCase,← checkEqSpec]
  cases checkEq v1 v2 with
  | none => rfl
  | some b =>
    simp only [ofOptBool,eqResultCase,listResult]
    congr 1
    · cases mid; congr 1
      funext i j
      simp only [getPtrEq,setPtrEq,skipAnswers,const,update,shiftSeq,cond,id,bit1]
      by_cases hi : i = 0
      · subst hi; simp [shiftSeq,getPtrEq]
      · have h0 : 0 ≠ i := Ne.symm hi; simp [hi,h0,getPtrEq]
    · cases b <;> cases h0 : mid.ptrEq 0 0 <;> simp [boolV,cond,getPtrEq,h0]"),
  ("ops_evaluate_app","intro s env op es mem
  rw [single,evalApp]
  rcases h : evaluate s env es.reverse with ⟨mid,vs|err⟩
  · dsimp only
    rw [dispatchApp (by refine ⟨?_,?_,?_,?_⟩ <;> (rintro rfl; simp [holds,listSet] at mem))]
    simp only [applyOp,pairCase,resultCase]
    rcases hr : doApp (mid.refs,mid.ffi) op vs.reverse with _|⟨⟨_,_⟩,_⟩ <;> rfl
  · rfl"),
  ("op_type_sound","rintro c m vs op ts t store ffi ⟨ok,notCall,notPtrEq,hs,hop,free,args⟩
  have ordered := revRel args
  rw [List.reverse_reverse] at ordered
  obtain ⟨f,s',ffi',r,ext,typed,run,hr⟩ := opSound ffi ok hs notCall notPtrEq hop free ordered
  refine ⟨f,s',ffi',r,ext,typed,run,?_⟩
  rcases r with v | v | a
  · exact hr
  · exact hr
  · cases a <;> exact hr")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [opsEvaluation, opsSoundness] do
    Statements.proveAll x T evalSoundProofs

end Hol2Lean.CakeML.Ref.Article.Facts
