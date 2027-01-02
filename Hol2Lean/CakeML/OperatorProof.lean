import Hol2Lean.CakeML.ProgramTable
import Hol2Lean.CakeML.CallProof
import Hol2Lean.CakeML.OpenProof
import Hol2Lean.CakeML.PrimProof

/- Certificates for HOL4's complete definitions: all 59 operators, their
   typing rule, and evaluation with thunks and `Eval`. The clauses of the 44
   typed operators reuse the certificates of the smaller exports. -/
namespace Hol2Lean.CakeML.Ref.Article.Programs.Facts
open Candle Candle.Faithful Store Environment Article.Facts

section
open Lean Meta Elab Tactic

private def caseFns := [``Lib.pairCase,``Lib.listCase,``Lib.optionCase,``valueCase,``litCase,``cellCase,
  ``tyCase,``opCase,``thunkOpCase,``thunkViewCase,``thunkCase,``sumCase,``eqResultCase,``unchecked]

/-- Reduce nested case functions until one of them inspects an unknown value. -/
private partial def waiting (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let e := e.headBeta
  unless e.getAppFn.constName?.any caseFns.contains do return (e,none)
  let some i := (← getFunInfo e.getAppFn).paramInfo.findIdx? (·.isExplicit) | return (e,none)
  let (x,y) ← waiting (← whnfR (e.getArg! i))
  let e := mkAppN e.getAppFn (e.getAppArgs.set! i x)
  if (← isConstructorApp? x).isNone then return (e,y <|> some x)
  let some e ← delta? e | return (e,none)
  waiting (← whnfCore e)

/-- Prove that nested case distinctions agree, by cases on the values that
    they inspect. Goals that do not hold by computation remain. -/
private partial def settle (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let some (_,a,b) := (← instantiateMVars (← g.getType)).eq? | return [g]
  let (a,x) ← waiting a
  let (b,y) ← waiting b
  let g ← g.replaceTargetDefEq (← mkEq a b)
  if a == b then g.refl; return []
  let variables := [y,x].reduceOption.filter (·.isFVar)
  let (z,g) ← match variables, x == y, y with
    | z::_, _, _ => pure (z.fvarId!,g)
    | [], true, some z => do
      let (zs,g) ← g.generalize #[{expr := z}]
      pure (zs[0]!,g)
    | _, _, _ => return ← (do g.refl; return []) <|> return [g]
  return (← (← g.cases z).toList.mapM fun s => settle s.mvarId).flatten

elab "settle" : tactic => liftMetaTactic settle
end

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def syntaxProofs : List (String × String) := [
  ("lop_induction","exact fun _ ⟨a,b⟩ x => by cases x <;> assumption"),
  ("type_op_def","intro ts op t
  cases op <;> settle <;> simp [typeOp,every,Tlist,Tvector,Tarray] <;> grind")] ++
  Datatype.proofs ⟨"thunk_op","ThunkOp","thunkOpCase",3⟩ ++ Datatype.proofs ⟨"op","Op","opCase",59⟩

set_option linter.all false in
set_option maxRecDepth 20000 in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  for x in [fullOperators,fullTyping] do Statements.proveAll x T syntaxProofs

theorem mapCond (p : Prop) (x : Option A) (f : A → B) : (Lib.cond p x none).map f = Lib.cond p (x.map f) none := by
  by_cases h : p <;> simp [Lib.cond,h]

theorem testEq (o : Test) (p : Prim) (a b : Val) : (checkTest o p a b).map (· = true) =
    eqResultCase (doTest o p a b) some none := by
  simp only [doTest]
  cases checkTest o p a b <;> rfl

theorem arithEq (o : Arith) (a b : Int) :
    doArith o .int [.lit (.int a),.lit (.int b)] = (intArith o a b).map fun
      | none => .inl (divExn (E := Expr))
      | some i => .inr (.lit (.int i)) := rfl

theorem setInit (s : EvalState) (v : Val) : setInitialised (Lib.const True) (setClosure (Lib.const v) s) =
    {s with initialised := true, closure := v} := by
  simp only [setInitialised,setClosure,Lib.const,EvalState.mk.injEq,and_true,true_and]
  exact @decide_eq_true _ (Classical.propDecidable _) trivial

theorem skipEq (k : Nat) (f : Nat → Nat → A) : skipAnswers k f = Lib.update 0 (shiftSeq k (f 0)) f := by
  funext i j
  simp only [skipAnswers,Lib.update,eq_comm (a := i)]
  split <;> rfl

section
variable (s : State α)

theorem setAnswers {p : Nat → Nat → Prop} {q : Nat → Nat → Bool} (h : ∀ i j, p i j = (q i j = true)) :
    setPtrEq (Lib.const p) s = {s with ptrEq := q} := by
  have same : (fun i j => @decide (p i j) (Classical.propDecidable _)) = q := funext fun i => funext fun j => by
    rw [Bool.eq_iff_iff,@decide_eq_true_iff _ (Classical.propDecidable _),h]
  exact congrArg (fun q => ({s with ptrEq := q} : State α)) same

theorem answers : (fun i j => @decide (getPtrEq s i j) (Classical.propDecidable _)) = s.ptrEq :=
  funext fun _ => funext fun _ => Bool.decide_eq_true ..

theorem newEpoch : setPtrEq (Lib.const (shiftSeq (id (Lib.bit1 Nat.zero)) (getPtrEq s))) s =
    {s with ptrEq := shiftSeq 1 s.ptrEq} := setAnswers s fun _ _ => rfl

theorem skipProps (k i j : Nat) : skipAnswers k (getPtrEq s) i j = (skipAnswers k s.ptrEq i j = true) := by
  simp only [skipAnswers,getPtrEq]
  split <;> rfl

theorem askOracle (o : EvalState) (c : List EvalCall × EvalCall) :
    getEvalOracle s (getInitialised o,c) = ((s.evalOracle (o.initialised,c)).1,fun v m q =>
      (s.evalOracle (o.initialised,c)).2 v m fun i j => @decide (q i j) (Classical.propDecidable _)) := by
  have same : @decide (getInitialised o) (Classical.propDecidable _) = o.initialised := Bool.decide_eq_true ..
  exact congrArg (fun b => ((s.evalOracle (b,c)).1,fun v m (q : Nat → Nat → Prop) =>
    (s.evalOracle (b,c)).2 v m fun i j => @decide (q i j) (Classical.propDecidable _))) same
end

section
variable {s : StoreIO α} {p : Prop} {a b : Option (StoreIO α × Result Val Val)}

theorem uncheckedFail {x} : unchecked (some (s,failure x)) = none := rfl
theorem uncheckedVal {v} : unchecked (some (s,.val v)) = some (s,.val v) := rfl
theorem uncheckedLet {f : A → Option (StoreIO α × Result Val Val)} {x} :
    unchecked (Lib.letIn f x) = Lib.letIn (fun x => unchecked (f x)) x := rfl

theorem uncheckedCond : unchecked (Lib.cond p a b) = Lib.cond p (unchecked a) (unchecked b) := by
  by_cases h : p <;> simp [Lib.cond,h]

theorem uncheckedOption {o : Option A} {f : A → Option (StoreIO α × Result Val Val)} :
    unchecked (Lib.optionCase o none f) = Lib.optionCase o none fun x => unchecked (f x) := by
  cases o <;> rfl
end

/-- HOL4 states the bounds of an unchecked access as one condition. -/
theorem withinBounds (i : Int) (n : Nat) (f : Nat → Option A) :
    Lib.cond (i < 0) none (Lib.letIn (fun k => Lib.cond (k ≥ n) none (f k)) (absInt (id i)).natAbs) =
      Lib.cond (0 ≤ i ∧ i.natAbs < n) (f i.natAbs) none := by
  change Lib.cond (i < 0) none (Lib.cond (i.natAbs ≥ n) none (f i.natAbs)) = _
  by_cases neg : i < 0
  · simp [Lib.cond,neg,Int.not_le.mpr neg]
  · by_cases less : i.natAbs < n
    · simp [Lib.cond,neg,less,Int.not_lt.mp neg,Nat.not_le.mpr less]
    · simp [Lib.cond,neg,less,Nat.not_lt.mp less]

theorem mergeCond (p q r : Prop) (x : Option A) :
    Lib.cond (¬r) none (Lib.cond (p ∧ q) x none) = Lib.cond (p ∧ q ∧ r) x none := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all [Lib.cond]

/-- The certificates for the typed operators. Each one lists its clauses in order. -/
private def typed := [
  ("ops_do_app_misc",["listAppend","equality","configGC","ptrEq"]),
  ("ops_do_app_vec",["vfromList","vsub","vlength","copyVecVec"]),
  ("ops_do_app_arr",["aalloc","aallocEmpty","asub","alength","aupdate","copyVecArr","copyArrVec","copyArrArr"]),
  ("ops_do_app_str",["implode","explode","strsub","strlen","strcat","copyStrStr","strScanEq","strScanNeq"]),
  ("ops_do_app_w8",["aw8alloc","aw8sub","aw8length","aw8update","copyAw8Aw8","aw8ScanEq","aw8ScanNeq"]),
  ("prim_do_app",["arith","convert","test","polyCompare"]),
  ("prim_do_app_bytes",["aw8subBit","aw8updateBit","copyStrAw8","copyAw8Str","ffi"])]

/-- One clause of a certificate, applied to the parameters of its operator. -/
private def clauses : List (String × String × String) := typed.flatMap fun (fact,ops) =>
  ops.zipIdx.map fun (op,i) =>
    let params := match op with | "arith" | "convert" | "test" => " a b" | "ffi" => " a" | _ => ""
    (op,params,s!"({fact} a0){String.join (List.replicate i ".2")}{if i + 1 < ops.length then ".1" else ""} s t{params} vs")

private def applicationProof := "intro s t op vs
  cases op with
  | call | eval | thunk _ | aallocFixed => rfl
  | alloc => settle
  | read => settle; simp only [doApp,doTyped]; cases CakeML.lookup _ s <;> first | rfl | cases ‹Cell Val› <;> rfl
  | write => settle; simp only [doApp,doTyped,writeRefEq]; generalize assign _ _ _ = out; cases out <;> rfl
  | envId => settle <;> simp [doApp,doTyped]
  | unsafeIndexArith o => settle; simp only [doApp]; rcases indexArith s o vs with _ | _ | _ <;> rfl
  | unsafeIndexTest o =>
    settle; simp only [doApp,testIndex]
    rcases indexTest s o vs with _ | _ | _ <;> simp [optionCase,boolV,cond]
  | xorAw8StrUnsafe =>
    settle
    simp only [doApp]
    rcases CakeML.lookup _ s with _ | _ | ws | _ | _ <;> try rfl
    simp only [optionCase,cellCase,writeBytesEq]
    change _ = optionCase (xorBytes (List.map Words.charToWord _) ws) none _
    rcases xorBytes _ ws with _ | us <;> try rfl
    simp only [Option.bind_some,optionCase]
    generalize assign _ _ _ = out; cases out <;> rfl" ++
  String.join (clauses.map fun (op,params,fact) => s!"\n  | {op}{params} => exact ({fact}).trans (by settle)") ++
  String.join (["strsub","vsub","asub","aupdate","aw8sub","aw8update","aw8subBit","aw8updateBit"].map fun op =>
    s!"\n  | {op}Unsafe =>
    refine (congrArg unchecked ({((clauses.lookup op).map (·.2)).getD ""})).trans ?_; settle
    simp only [uncheckedLet,uncheckedCond,uncheckedOption,uncheckedFail,uncheckedVal] <;>
      first | exact withinBounds _ _ _ | exact mergeCond _ _ _ _")

private def runtimeProofs : List (String × String) := [
  ("dest_thunk_def","refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try rfl
  simp only [destThunk]
  rcases CakeML.lookup _v1 _v2 with _ | _ | _ | _ | ⟨_ | _,_⟩ <;> try rfl
  all_goals simp only [optionCase,cellCase,thunkCase,iteCond,checkPropIff]"),
  ("update_thunk_def","refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try rfl
  · simp only [updateThunk,checkPropFalse,Bool.false_eq_true,false_or,writeThunkEq]
    cases destThunk [_v2] _v1 <;> rfl
  · rcases _v5 with _ | _ <;> try rfl
    rcases _v3 with _ | ⟨_,_ | _⟩ <;> simp [updateThunk]"),
  ("bad_thunk_update_def",compute),
  ("thunk_op_def","intro s t o vs
  settle
  · cases o <;> rfl
  · simp only [thunkOp,iteCond]; rfl
  · simp [thunkOp]
  · simp only [thunkOp,checkPropIff,writeThunkEq]
    generalize assign _ _ _ = out
    by_cases e : ‹Prop› <;> by_cases b : badUpdate ‹ThunkMode› ‹Val› s <;> cases out <;> simp [e,b,cond,optionCase]"),
  ("xor_bytes_def","refine ⟨fun _ => rfl,fun _ _ => rfl,fun vs ws v w => ?_⟩
  simp only [xorBytes]
  cases xorBytes ws vs <;> rfl"),
  ("index_in_bounds_def",compute),
  ("index_witness_length_def","refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> try rfl
  simp only [witnessLimit]
  rcases CakeML.lookup _v4 _v0 with _ | _ | _ | _ | _ <;> rfl"),
  ("unsafe_index_bound_def",compute),
  ("do_unsafe_index_arith_def","intro s o vs
  settle
  simp only [indexArith,arithEq]
  rcases indexLimit _ _ with _ | limit <;> try rfl
  simp only [optionCase,Option.bind_some,iteCond]
  refine congrArg (cond _ · none) ?_
  rcases intArith _ _ _ with _ | _ | _ <;> first | rfl | exact iteCond _ _"),
  ("do_unsafe_index_test_def","intro s o vs
  settle
  simp only [testIndex,indexTest]
  rcases indexLimit _ _ with _ | limit <;> try rfl
  simp only [optionCase,Option.bind_some,iteCond,mapCond,testEq]"),
  ("nat_to_v_def",compute),
  ("data_v_def","refine ⟨fun v => ?_,eq_true rfl,fun _ _ => ?_⟩
  · cases v <;> simp [dataValue,dataValues,isData,valueCase]
  · simp [dataValue,dataValues,areData]"),
  ("eval_error_msg_def","intro msg
  simp only [evalMessage,iteCond]
  rfl"),
  ("do_eval_def","intro vs es
  rcases es with _ | ⟨decode,⟨_,_,_⟩,_,_,_,_⟩ <;> settle <;> try simp [decodeCall]; done
  simp only [decodeCall]
  cases decode _ <;> first | rfl | exact iteCond _ _"),
  ("do_eval_init_def","intro vs es
  settle <;> try simp [evalInit]; done
  rw [setInit]
  simp only [evalInit,getInitialised,getInitOK,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true,iteCond]"),
  ("reset_env_generation_def","intro old s
  settle"),
  ("do_app_def",applicationProof),
  ("skip_ptr_eq_def","exact skipEq"),
  ("do_eval_res_def","intro vs s
  unfold callEval
  generalize h : s.evalState = old
  generalize decodeCall vs old = out
  rcases old with _ | old <;> settle <;> try rfl
  dsimp only
  rw [askOracle]
  rcases s.evalOracle _ with ⟨_ | _,skip⟩
  · rw [newEpoch]; rfl
  · dsimp only [optionCase]
    rw [answers,setAnswers s (skipProps s _),← h]")] ++ Datatype.proofs ⟨"dest_thunk_ret","ThunkView","thunkViewCase",3⟩

set_option linter.all false in
set_option maxRecDepth 20000 in
set_option Elab.async false in
open Lean in
run_cmd do Statements.proveAll fullRuntime (← ofExcept checkedTable) runtimeProofs

section
variable (t : State α) (vs : List Val)

/-- The result for one expression as HOL4's evaluator for lists returns it. -/
def listed (out : State α × Result Val Val) : State α × Result (List Val) Val := (out.1,listResult out.2)

theorem singleEq (s : State α) (env : Env) (e : Expr) : evaluate s env [e] = listed (evalOne e s env) := single s env e

theorem callEq : listed (dispatch evalOne .call t vs.reverse) = Lib.optionCase (doOpApp vs)
    (t,failure (.abort .typeError)) fun p => Lib.pairCase p fun env e =>
      Lib.cond (t.clock = 0) (t,failure (.abort .timeout)) (evaluate (decClock t) env [e]) := by
  simp only [dispatch,ite_true,List.reverse_reverse]
  rcases doOpApp vs with _ | ⟨env,e⟩ <;> try rfl
  simp only [Lib.optionCase,Lib.pairCase,← iteCond,singleEq]
  split <;> rfl

theorem forceEq : listed (force evalOne t vs) = thunkViewCase (destThunk vs t.refs)
    (t,failure (.abort .typeError)) (t,failure (.abort .typeError)) fun m v => thunkCase m (t,.val [v])
      (Lib.optionCase (doOpApp [v,.con none []]) (t,failure (.abort .typeError)) fun p => Lib.pairCase p fun env e =>
        Lib.cond (t.clock = 0) (t,failure (.abort .timeout)) (Lib.pairCase (evaluate (decClock t) env [e]) fun u r =>
          resultCase r (fun ws => Lib.optionCase (updateThunk vs u.refs ws) (u,failure (.abort .typeError))
            fun refs => (setRefs (Lib.const refs) u,.val ws)) fun x => (u,failure x))) := by
  unfold force
  rcases destThunk vs t.refs with _ | _ | ⟨_ | _,v⟩ <;> try rfl
  dsimp only [thunkViewCase,thunkCase]
  rcases doOpApp [v,.con none []] with _ | ⟨env,e⟩ <;> try rfl
  dsimp only [Lib.optionCase,Lib.pairCase]
  rw [singleEq,← iteCond]
  split <;> try rfl
  rcases evalOne e (decClock t) env with ⟨u,v | x⟩ <;> try rfl
  dsimp only [andThen,listed,listResult,resultCase]
  cases updateThunk vs u.refs [v] <;> rfl

theorem runEvalEq : listed (runEval evalOne t vs) = Lib.optionCase (evalInit vs t.evalState)
    (Lib.pairCase (callEval vs t) fun u r => resultCase r (fun x => sumCase x (fun v => (u,.val [v]))
      fun p => Lib.pairCase p fun env ds => Lib.cond (u.clock = 0) (u,failure (.abort .timeout))
        (Lib.pairCase (evaluateDecs (decClock u) env ds) fun w r => resultCase r
          (fun inner => Lib.optionCase (declareEnv w.evalState (extendEnv inner env)) (w,failure (.abort .typeError))
            fun p => Lib.pairCase p fun x es => (setEvalState (Lib.const (resumeGeneration t.evalState es)) w,
              .val [.con none [x,.lit (.str (.implode []))]]))
          fun e => errCase e
            (fun x => (setEvalState (Lib.const (resumeGeneration t.evalState w.evalState)) w,failure (.raise x)))
            fun a => (w,failure (.abort a)))) fun e => (u,failure e))
    fun es => (setEvalState (Lib.const (some es)) t,.val [.con none []]) := by
  unfold runEval
  rcases evalInit vs t.evalState with _ | es <;> try rfl
  dsimp only [Lib.optionCase]
  rcases callEval vs t with ⟨u,(v | ⟨env,ds⟩) | e⟩ <;> try rfl
  dsimp only [andThen,Lib.pairCase,resultCase,sumCase]
  rw [← iteCond]
  split <;> try rfl
  dsimp only [evaluateDecs]
  rcases runDecs evalOne ds (decClock u) env with ⟨w,inner | _ | _⟩ <;> try rfl
  dsimp only [resultCase]
  rcases declareEnv w.evalState (extendEnv inner env) with _ | ⟨x,es⟩ <;> rfl

theorem pointersEq : listed (dispatch evalOne .ptrEq t vs.reverse) = Lib.listCase vs
    (t,failure (.abort .typeError)) fun v ws => Lib.listCase ws (t,failure (.abort .typeError)) fun w rest =>
      Lib.listCase rest (eqResultCase (doEq v w) (fun b => (setPtrEq (Lib.const (Lib.update 0
        (shiftSeq (id (Lib.bit1 0)) (getPtrEq t 0)) (getPtrEq t))) t,.val [boolV (b ∧ getPtrEq t 0 0)]))
          (t,failure (.abort .typeError))) fun _ _ => (t,failure (.abort .typeError)) := by
  simp only [dispatch,reduceCtorEq,ite_false,ite_true,List.reverse_reverse]
  rcases vs with _ | ⟨v,_ | ⟨w,_ | _⟩⟩ <;> try rfl
  simp only [Lib.listCase,← checkEqSpec]
  rcases checkEq v w with _ | b <;> try rfl
  have same := setAnswers t fun i j => (congrFun (congrFun (skipEq 1 (getPtrEq t)).symm i) j).trans (skipProps t 1 i j)
  refine Prod.ext same.symm ?_
  cases b <;> cases h : t.ptrEq 0 0 <;> simp [listed,listResult,eqResultCase,ofOptBool,boolV,Lib.cond,getPtrEq,h]

theorem applyEq (op : Op) : listed (applyOp op t vs.reverse) = Lib.optionCase (doApp (t.refs,t.ffi) op vs)
    (t,failure (.abort .typeError)) fun p => Lib.pairCase p fun s r => Lib.pairCase s fun refs ffi =>
      (setRefs (Lib.const refs) (setFfi (Lib.const ffi) t),listResult r) := by
  simp only [applyOp,List.reverse_reverse]
  rcases doApp (t.refs,t.ffi) op vs with _ | ⟨⟨_,_⟩,_⟩ <;> rfl
end

theorem condTrue {p : Prop} (h : p) (x y : A) : Lib.cond p x y = x := ite_eq_left h
theorem condFalse {p : Prop} (h : ¬p) (x y : A) : Lib.cond p x y = y := ite_eq_right h

private def evaluationProof := "refine ⟨evaluate_nil a0,fun s rest env f e => ?_,fun _ _ _ => ref_evaluate_lit a0 _ _ _,
    data_evaluate_raise a0,fun _ _ _ _ => match_evaluate_handle a0 _ _ _ _,fun _ _ _ _ => data_evaluate_con a0 _ _ _ _,
    fun _ _ _ => ref_evaluate_var a0 _ _ _,fun _ _ _ _ => ref_evaluate_fun a0 _ _ _ _,fun s op es env => ?_,
    fun _ _ _ _ _ => data_evaluate_log a0 _ _ _ _ _,fun _ _ _ _ _ => data_evaluate_if a0 _ _ _ _ _,
    fun _ _ _ _ => match_evaluate_mat a0 _ _ _ _,fun _ _ _ _ _ => ref_evaluate_let a0 _ _ _ _ _,
    fun _ _ _ _ => call_letrec a0 _ _ _ _,fun _ _ _ _ => (match_evaluate_annotation a0).1 _ _ _ _,
    fun _ _ _ _ => (match_evaluate_annotation a0).2 _ _ _ _,fun _ _ _ _ => open_evaluate_open a0 _ _ _ _,
    fun _ _ _ _ => open_evaluate_assert a0 _ _ _ _,fun _ _ _ _ => match_rows_nil a0 _ _ _ _,
    fun _ _ _ _ _ _ _ _ => match_rows_cons a0 _ _ _ _ _ _ _ _⟩
  · refine (evaluate_cons a0 s env e (f::rest)).trans ?_
    rw [singleEq]
    rcases evalOne e s env with ⟨t,v | x⟩ <;> rfl
  · refine (singleEq s env (.app op es)).trans ?_
    rw [evalApp]
    rcases evaluate s env es.reverse with ⟨t,vs | x⟩ <;> try rfl
    dsimp only [pairCase,resultCase]
    rw [← List.reverse_reverse vs]
    generalize vs.reverse = vs
    rw [List.reverse_reverse]
    by_cases call : op = .call
    · subst call; exact (callEq t vs).trans (condTrue rfl _ _).symm
    rw [condFalse call]
    by_cases forced : op = .thunk .force
    · subst forced; rw [condTrue rfl]
      exact (congrArg (fun vs => listed (force evalOne t vs)) vs.reverse_reverse).trans (forceEq t vs)
    rw [condFalse forced]
    by_cases run : op = .eval
    · subst run; rw [condTrue rfl]
      exact (congrArg (fun vs => listed (runEval evalOne t vs)) vs.reverse_reverse).trans (runEvalEq t vs)
    rw [condFalse run]
    by_cases pointers : op = .ptrEq
    · subst pointers; exact (pointersEq t vs).trans (condTrue rfl _ _).symm
    rw [condFalse pointers,dispatchApp ⟨call,forced,run,pointers⟩]
    exact applyEq t vs op"

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do Statements.proveAll fullEvaluation (← ofExcept checkedTable) [("evaluate_def",evaluationProof)]

end Hol2Lean.CakeML.Ref.Article.Programs.Facts
