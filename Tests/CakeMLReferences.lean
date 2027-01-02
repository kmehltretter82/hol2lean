import Hol2Lean.CakeML.References
import Hol2Lean.CakeML.InitialConstructors

namespace Hol2Lean.CakeML.Ref.Tests
open Candle Candle.Faithful Store Article.Facts

example : Meaning.Holds Article.Table.table ref_evaluate_sound.source := ref_evaluate_sound.holds
example : Meaning.Holds Article.Table.table ref_op_sound.source := ref_op_sound.holds

-- Every name has one meaning, in this closed table and in a family of tables.
example : (Article.Table.table.map Meaning.Constant.name).Nodup := Article.Table.distinct
example (model) : ((Weakening.Table.table model).map Meaning.Constant.name).Nodup :=
  Weakening.Table.distinct model

-- Both binder expansion proofs are supplied by the concrete typing rules.
example : Meaning.Holds (Weakening.Table.table withWeakening) Weakening.type_v_weakening.source :=
  Weakening.type_v_weakening.holds withWeakening

private def r := lit "r"
private def one : Expr := .lit (.int 1)
private def seven : Expr := .lit (.int 7)
private def refOne : Expr := .app .alloc [one]
private def localRef : Expr := .var (.short r)
private def readRef : Expr := .app .read [localRef]
private def writeSeven : Expr := .app .write [localRef,seven]
private def program : Expr := .letE (some r) refOne (.letE none writeSeven readRef)

-- (let _ = r := 7 in r) := !r. Evaluating the right argument
-- first saves the initial 1. Left-to-right evaluation would leave 7.
private def orderTest : Expr :=
  .letE (some r) refOne (.letE none (.app .write [.letE none writeSeven localRef,readRef]) readRef)

private def machine : State Unit :=
  ⟨[],⟨fun _ _ _ _ => .final .failed,(),[]⟩,13,9,0,fun _ _ => true,none,fun _ => (none,fun _ _ _ => 0)⟩

private def values : Env := ⟨nsEmpty,nsEmpty⟩
private def types : TypeEnv := ⟨nsEmpty,nsEmpty,nsEmpty⟩
private def localTypes := Context.name r 0 (Tref Tint) .empty

private theorem absent (i : Name) : nsLookup (nsEmpty : Names A) i = none := by
  cases i <;> simp [nsEmpty,nsLookup,Lib.lookup,Lib.optionCase]

private theorem valid : okEnv types := by
  simp [okEnv,types,okVals,okCtors,okAbbrev,nsAll,absent]

private theorem mono : Mono types.v := by simp [Mono,types,absent]

private theorem emptyMatch {A B : Type} (rel : Name → A → B → Prop) : nsAll2 rel nsEmpty nsEmpty := by
  have empty (A : Type) (path : List MLString) :
      nsLookupMod (nsEmpty : Names A) path = none ↔ path ≠ [] := by
    cases path <;> simp [nsEmpty,nsLookupMod,Lib.lookup,Lib.optionCase]
  simp [nsAll2,nsSub,absent,empty]

private theorem matched : typeEnv Has initialCtors fempty values types :=
  ⟨emptyMatch _,emptyMatch _⟩

private theorem initialStore : StoreOK initialCtors machine.refs fempty := by
  change typeStore (typeV staticModel) initialCtors [] fempty
  simp [typeStore,flookup_empty,CakeML.lookup]

private theorem typedAlloc : Typed types .empty refOne (Tref Tint) :=
  .app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ (by simp [Tref,Tint,checkFree])

private theorem typedName : Typed types localTypes localRef (Tref Tint) := by
  have entry : lookupVar (.short r) localTypes types = some (0,Tref Tint) := by
    simp [localTypes,lookupVar,lookupE,localLookup,Lib.optionCase,Tref,Tint,shift]
  simpa only [subEmpty,localRef] using
    (Typed.var (args := []) rfl (fun _ => nofun) entry)

private theorem typedRead : Typed types localTypes readRef Tint :=
  .app (.cons typedName .nil) rfl (by simp [Tint,checkFree])

private theorem write {a b} (ha : Typed types localTypes a (Tref Tint))
    (hb : Typed types localTypes b Tint) : Typed types localTypes (.app .write [a,b]) (Ttup []) :=
  .app (.cons ha (.cons hb .nil)) ⟨Tint,rfl,rfl⟩ (by simp [Ttup,checkFree])

private theorem typedWrite : Typed types localTypes writeSeven (Ttup []) :=
  write typedName .lit

private theorem typedProgram : Typed types .empty program Tint :=
  .letE typedAlloc (.letE typedWrite typedRead)

private theorem typedOrder : Typed types .empty orderTest Tint :=
  .letE typedAlloc (.letE (write (.letE typedWrite typedName) typedRead) typedRead)

private def result (n : Int) : State Unit × Result (List Val) Val :=
  ({machine with refs := [.ref (.lit (.int n))]},.val [.lit (.int n)])

-- Run the executable evaluator as well as proving the equations below.
private def observe (es : List Expr) :=
  match evaluate machine values es with
  | (_, .val [.lit (.int n)]) => some n
  | _ => none

#guard observe [program] == some 7
#guard observe [orderTest] == some 1

-- Lookup failure propagates through a list after the successful allocation.
#guard match evaluate machine values [refOne,localRef] with
  | (s,.err (.abort .typeError)) => s.refs.length == 1
  | _ => false

#guard match evaluate machine values [.app .read [one]] with
  | (_, .err (.abort .typeError)) => true
  | _ => false

#guard match evaluate machine values [.app .alloc [one,seven]] with
  | (_, .err (.abort .typeError)) => true
  | _ => false

#guard match evaluate machine values [.letE (some r) refOne (.fn r localRef)] with
  | (_, .val [.closure e _ _]) =>
    match resolve e.v (.short r) with
    | some (.loc _ 0) => true
    | _ => false
  | _ => false

private theorem programRun : evaluate machine values [program] = result 7 := by
  simp [program,values,result,refOne,one,seven,writeSeven,readRef,localRef,evaluate,
    sequence,evalOne,layer,dispatch,applyOp,doApp,doTyped,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
    nsEmpty,nsBind,Lib.optionCase,resolve,search]

private theorem orderRun : evaluate machine values [orderTest] = result 1 := by
  simp [orderTest,values,result,refOne,one,seven,writeSeven,readRef,localRef,evaluate,
    sequence,evalOne,layer,dispatch,applyOp,doApp,doTyped,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
    nsEmpty,nsBind,Lib.optionCase,resolve,search]

/-- Apply the exported soundness statement to an actual execution. -/
theorem consume {e n} (typed : Typed types .empty e Tint) (run : evaluate machine values [e] = result n) :
    ∃ m, StoreOK initialCtors [.ref (.lit (.int n))] m ∧
      storeTypeExtension fempty m ∧ Has 0 initialCtors m (.lit (.int n)) Tint := by
  obtain ⟨m,out,ext,_,_,_,vals⟩ :=
    ref_evaluate_sound Unit machine values [e] (result n).2 (result n).1 types [Tint] fempty initialCtors
      ⟨run,valid,initialGood,matched,mono,initialStore,.cons typed .nil⟩
  exact ⟨m,out,ext,(show listRel (Has 0 initialCtors m) [.lit (.int n)] [Tint] from vals _ rfl).1⟩

example := consume typedProgram programRun
example := consume typedOrder orderRun

-- The stronger progress theorem applies to a sequence with zero clock ticks.
example : ∃ f store vs, storeTypeExtension fempty f ∧ StoreOK initialCtors store f ∧
    evaluate machine values [program,orderTest] = ({machine with refs := store},.val vs) ∧
    listRel (Has 0 initialCtors f) vs [Tint,Tint] :=
  callFreeSound initialGood valid initialStore matched (.cons typedProgram (.cons typedOrder .nil))
    (by simp [program,orderTest,quiet,writeSeven,readRef,refOne,one,seven,localRef])

run_cmd do
  for n in [``programRun,``orderRun,``consume,``withWeakening,``initialGood,``evaluateSound,
      ``ref_evaluate_sound.holds,``ref_op_sound.holds] do
    discard <| Statements.checkedAxioms n

-- Well-typed but different interpretations must fail agreement, both for
-- expression typing and for the function typing provider.
private def rejectsAll : Static := {staticModel with typeE := fun _ _ _ _ => False}
private def rejectsBodies : Expressions := {expressions with typeE := fun _ _ _ _ => False}

open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  let slot (table : Statements.Table) (n : String) : Elab.Command.CommandElabM Nat := do
    let some i := table.constants.findIdx? fun t => Statements.nameOf t == n
      | throwError "missing {n} in {table.space}"
    return i
  for (U,n,good,bad) in [
      (← ofExcept Source.checkedTable,"HOL4.typeSystem.type_e",``staticModel,``rejectsAll),
      (← ofExcept Forms.checkedTable,"HOL4.typeSystem.type_funs",``expressions,``rejectsBodies)] do
    let i ← slot T n
    let j ← slot U n
    let saved ← get
    Alignment.agree T i U j (some good)
    set saved
    let err ← try
      Alignment.agree T i U j (some bad)
      pure ""
    catch e => e.toMessageData.toString
    set saved
    unless err.contains "type mismatch" do throwError "unexpected result for a changed {n}: {err}"

open Lean in
run_cmd do
  for (consumer,law) in [
      (``consume,``ref_evaluate_sound), (``ref_evaluate_sound,``evaluateSound),
      (``ref_op_sound,``primitive), (``primitive,``Source.Facts.store_assign_type_sound),
      (``primitive,``Source.Facts.store_alloc_type_sound), (``primitive,``Source.Facts.type_s_reference)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"

example : Meaning.Holds Article.Table.table expression_type_sound.source := expression_type_sound.holds
example : Meaning.Holds Article.Table.table opapp_type_sound.source := opapp_type_sound.holds
example : Meaning.Holds Article.Table.table value_instantiation.source := value_instantiation.holds

private def x := lit "x"
private def f := lit "f"
private def g := lit "g"
private def useName (n : MLString) := Expr.var (.short n)
private def call (fn arg : Expr) := Expr.app .call [fn,arg]
private def ident := Expr.fn x (useName x)
private def identity (t : Ty) := Tfn t t
private def loop := Expr.letrec [(f,x,call (useName f) (useName x))] (call (useName f) seven)
private def mutualCall := Expr.letrec [(f,x,call (useName g) (useName x)),(g,x,useName x)] (call (useName f) seven)
private def ticks (n : Nat) := {machine with clock := n}

-- A call exhausts the clock after its operands have finished.
private def effect := call (.fn x one) refOne
private def captured := Expr.letE (some r) seven
  (.letE (some f) (.fn x (useName r)) (.letE (some r) one (call (useName f) one)))

#guard match evaluate (ticks 0) values [effect] with
  | (s,.err (.abort .timeout)) => s.refs.length == 1 && s.clock == 0
  | _ => false
#guard match evaluate (ticks 0) values [call one one] with
  | (_, .err (.abort .typeError)) => true
  | _ => false
#guard match evaluate (ticks 1) values [captured] with
  | (s,.val [.lit (.int 7)]) => s.clock == 0
  | _ => false
#guard match evaluate (ticks 2) values [mutualCall] with
  | (s,.val [.lit (.int 7)]) => s.clock == 0
  | _ => false
#guard match evaluate (ticks 1) values [mutualCall] with
  | (s,.err (.abort .timeout)) => s.clock == 0
  | _ => false
#guard match evaluate (ticks 13) values [loop] with
  | (s,.err (.abort .timeout)) => s.clock == 0
  | _ => false
#guard match evaluate (ticks 1) values [.letrec [(f,x,one),(f,x,seven)] one] with
  | (s,.err (.abort .typeError)) => s.clock == 1
  | _ => false
#guard match doOpApp [.recclosure values [(f,x,one)] g,.lit (.int 0)] with
  | none => true
  | _ => false

-- Instantiation is checked independently of the executable tests. The
-- identity closure is generalized once, then used at two different types.
private def generalized := Tfn (.db 0) (.db 0)
private def polyContext := Context.name f 1 generalized .empty
private def polyValues : Env := {values with v := nsBind f (.closure values x (useName x)) values.v}
private def polyProgram := [call (useName f) one, call (useName f) refOne]

private theorem localUse {g : TypeEnv} {d : Context} {t : Ty} {name : MLString}
    (entry : lookupVar (.short name) d g = some (0,t)) : Typed g d (useName name) t :=
  subEmpty t ▸ Typed.var (args := []) rfl (fun _ => nofun) entry

private theorem typedIdent : Typed types (bindTvar 1 .empty) ident generalized :=
  .fn (by simp [bindTvar,numTvs,checkFree]) (localUse (by simp [lookupLocal]))

private theorem polyMatch : Matches initialCtors fempty polyValues types polyContext := by
  have v : Has 1 initialCtors fempty (.closure values x (useName x)) generalized := by
    cases typedIdent
    case fn free body =>
      exact roll (.closure (Γ := types) (Δ := .empty)
        ⟨valid,trivial,rfl,matched.1,matched.2,free,body⟩)
  exact ⟨matched.1,bindSub matched.2.1 v,bindSub matched.2.2 v⟩

private theorem polyUse {t : Ty} (free : checkFree 0 [] t) :
    Typed types polyContext (useName f) (identity t) := by
  have entry : lookupVar (.short f) polyContext types = some (1,generalized) := by
    simp [polyContext,lookupVar,lookupE,localLookup,shiftClosed 1 0 generalized
      (by simp [generalized,Tfn,checkFree]),Lib.optionCase]
  have typed := Typed.var (args := [t]) rfl (by simpa [polyContext,numTvs]) entry
  simpa [generalized,identity,Tfn,Ref.instantiate,Lib.el,Lib.hd,useName] using typed

private theorem typedCall {d fn arg a b} (funTy : Typed types d fn (Tfn a b))
    (argTy : Typed types d arg a) (free : checkFree (numTvs d) [] b) :
    Typed types d (call fn arg) b :=
  .app (.cons funTy (.cons argTy .nil)) ⟨_,rfl⟩ free

private theorem typedPoly : TypedList types polyContext polyProgram [Tint,Tref Tint] :=
  .cons (typedCall (polyUse (freeLit (.int 1))) .lit (freeLit (.int 1)))
    (.cons (typedCall (polyUse (by simp [Tref,Tint,checkFree]))
      (.app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ (by simp [numTvs,polyContext,Tref,Tint,checkFree]))
      (by simp [numTvs,polyContext,Tref,Tint,checkFree])) .nil)

private def polyResult : State Unit × Result (List Val) Val :=
  ({machine with refs := [.ref (.lit (.int 1))]},.val [.lit (.int 1),.loc True 0])

#guard match evaluate (ticks 2) polyValues polyProgram with
  | (s,.val [.lit (.int 1),.loc _ 0]) => s.clock == 0 && s.refs.length == 1
  | _ => false

private theorem evalVar (i : Name) (s : State Unit) (e : Env) :
    evalOne (.var i) s e =
      match resolve e.v i with
      | none => (s,.err (.abort .typeError))
      | some v => (s,.val v) := by
  rw [(unfoldClock s _ _).1,layer]
  rfl

private theorem evalLit (l : Literal) (s : State Unit) (e : Env) :
    evalOne (.lit l) s e = (s,.val (.lit l)) := by
  rw [(unfoldClock s _ _).1,layer]

private theorem polyRun : evaluate (ticks 2) polyValues polyProgram = polyResult := by
  simp [polyProgram,polyResult,ticks,polyValues,values,machine,call,one,useName,refOne,
    evaluate,sequence,evalApp,evalVar,evalLit,dispatch,applyOp,doOpApp,decClock,doApp,doTyped,alloc,
    nsEmpty,nsBind,resolve,search,x,f,Candle.lit]

private theorem timeoutRun : evaluate machine values [effect] =
    (polyResult.1,.err (.abort .timeout)) := by
  simp [polyResult,values,machine,call,one,refOne,effect,
    evaluate,sequence,evalOne,layer,dispatch,applyOp,doOpApp,doApp,doTyped,alloc,
    nsEmpty,nsBind]

private theorem polyBase : Base types polyContext :=
  ⟨valid,⟨by simp [generalized,numTvs,Tfn,checkFree],trivial⟩,rfl⟩

private theorem polyPreserved :
    ∃ m, StoreOK initialCtors polyResult.1.refs m ∧ storeTypeExtension fempty m ∧
      Has 0 initialCtors m (.loc True 0) (Tref Tint) := by
  obtain ⟨m,hs,ext,_,_,vs⟩ :=
    expression_type_sound Unit initialCtors (ticks 2) polyValues polyProgram polyResult.2 polyResult.1
      types polyContext [Tint,Tref Tint] 0 fempty
      ⟨polyRun,valid,polyBase.localOK,initialGood,rfl,polyMatch,initialStore,fun no => (no rfl).elim,typedPoly⟩
  change listRel (Has 0 initialCtors m) [.lit (.int 1),.loc True 0] [Tint,Tref Tint] at vs
  exact ⟨m,hs,ext,vs.2.1⟩

private theorem typedEffect : Typed types .empty effect Tint :=
  typedCall (.fn (by simp [numTvs,Tref,Tint,checkFree]) .lit) typedAlloc (freeLit (.int 1))

private theorem timeoutPreserved :
    ∃ m, StoreOK initialCtors [.ref (.lit (.int 1))] m ∧ storeTypeExtension fempty m := by
  obtain ⟨m,hs,ext,_⟩ :=
    expression_type_sound Unit initialCtors machine values [effect] (.err (.abort .timeout))
      polyResult.1 types .empty [Tint] 0 fempty
      ⟨timeoutRun,valid,trivial,initialGood,rfl,matched,initialStore,fun no => (no rfl).elim,.cons typedEffect .nil⟩
  exact ⟨m,hs,ext⟩

private theorem typedLoop : Typed types .empty loop Tint := by
  refine Typed.letrec (bs := [(f,Tfn Tint Tint)]) (.cons ?_ ?_ .nil rfl) ?_
  · simp [Tfn,Tint,checkFree]
  · refine typedCall (a := Tint) (localUse ?_) (localUse ?_) (freeLit (.int 0))
    all_goals simp [bindVars,lookupLocal,show f ≠ x by decide]
  · exact typedCall (a := Tint) (localUse (by simp [bindVars,lookupLocal])) .lit (freeLit (.int 0))

private theorem identRun : evaluate machine values [ident] =
    (machine,.val [.closure values x (useName x)]) := by
  rw [single,(unfoldClock machine _ _).1,ident,layer]
  rfl

private theorem generalizedResult :
    ∃ m, Has 1 initialCtors m (.closure values x (useName x)) generalized := by
  obtain ⟨m,_,_,_,_,result⟩ :=
    expression_type_sound Unit initialCtors machine values [ident] (.val [.closure values x (useName x)])
      machine types .empty [generalized] 1 fempty
      ⟨identRun,valid,trivial,initialGood,rfl,matched,initialStore,by simp [Imp,every,ident,isValue],.cons typedIdent .nil⟩
  exact ⟨m,(show listRel (Has 1 initialCtors m) [.closure values x (useName x)] [generalized] from result).1⟩

-- The value restriction excludes generalizing an allocation or a call.
example : ¬isValue refOne ∧ ¬isValue effect := by simp [refOne,effect,call,isValue]
example : ¬typeOp .call [Tfn Tint Tint,Tref Tint] Tint := by
  simp [typeOp,Tfn,Tint,Tref]

-- Even the well-typed recursive loop can only return a value or time out.
example (budget : Nat) :
    Checked initialCtors fempty (ticks budget) (quiet loop)
      (fun m v => Has 0 initialCtors m v Tint) (evalOne loop (ticks budget) values) :=
  soundAt initialGood budget (d := .empty) ⟨valid,trivial,rfl⟩ typedLoop (ticks budget) fempty values
    (Nat.le_refl _) initialStore matched

open Lean in
run_cmd do
  for n in [``typedLoop,``polyPreserved,``timeoutPreserved,``generalizedResult,``expression_type_sound.holds,
      ``opapp_type_sound.holds,``value_instantiation.holds,``callFreeSound] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [
      (``polyPreserved,``expression_type_sound), (``timeoutPreserved,``expression_type_sound),
      (``generalizedResult,``expression_type_sound), (``expression_type_sound,``evaluateSound),
      (``opapp_type_sound,``opAppSound), (``value_instantiation,``valueSubst)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"


-- Constructors, conditionals and exceptions. The environment offers three
-- predefined constructors under their source names.
private def yesName := lit "True"
private def nilName := lit "[]"
private def failName := lit "Bind"
private def dataValues : Env := ⟨values.v,
  nsBind yesName (0,.typeStamp (lit "True") 0 1)
    (nsBind nilName (0,.typeStamp (lit "[]") 1 0) (nsBind failName (0,.exnStamp 0) values.c))⟩
private def dataTypes : TypeEnv := ⟨types.v,
  nsBind yesName ([],[],Tbool_num)
    (nsBind nilName ([lit "'a"],[],Tlist_num) (nsBind failName ([],[],Texn_num) types.c)),types.t⟩

private def build (k : MLString) (es : List Expr) := Expr.con (some (.short k)) es
private def truth := build yesName []
private def empty := build nilName []
private def fail := Expr.raise (build failName [])
private def pair (a b : Expr) := Expr.con none [a,b]

private inductive Seen where
  | int (i : Int) | bool (b : Bool) | raised | wrong | other
  deriving DecidableEq

private def look (e : Expr) (clock := 9) : Seen × Nat :=
  match evaluate (ticks clock) dataValues [e] with
  | (s,.val [.lit (.int i)]) => (.int i,s.refs.length)
  | (s,.val [v]) => (((asBool v).map Seen.bool).getD .other,s.refs.length)
  | (s,.err (.raise (.con (some (.exnStamp 0)) []))) => (.raised,s.refs.length)
  | (s,.err (.abort .typeError)) => (.wrong,s.refs.length)
  | (s,_) => (.other,s.refs.length)

-- The right component runs first. Its exception leaves the left one alone.
#guard look (pair refOne fail) == (.raised,0)
#guard look (pair fail refOne) == (.raised,1)
-- A wrong arity or an unknown name is rejected before the arguments run.
#guard look (build yesName [refOne]) == (.wrong,0)
#guard look (build (lit "None") [refOne]) == (.wrong,0)
-- Connectives skip the right operand, conditionals the other branch.
#guard look (.log .either truth fail) == (.bool true,0)
#guard look (.log .both truth fail) == (.raised,0)
#guard look (.log .both (.log .both truth truth) truth) == (.bool true,0)
#guard look (.ifE truth one fail) == (.int 1,0)
-- Only the two Boolean constructors can be tested.
#guard look (.ifE one one one) == (.wrong,0)
#guard look (.log .both empty truth) == (.wrong,0)
-- An exception in a function body ends the computation around the call.
#guard look (.letE none (call (.fn x (.letE none refOne fail)) one) one) == (.raised,1)

example (b : Bool) : asBool (E := Expr) (if b then yes else no) = some b := (asBoolEq _ b).mpr rfl

private theorem dataValid : okEnv dataTypes := by
  refine ⟨valid.1,?_,valid.2.2⟩
  intro i p h
  simp only [dataTypes,types,lookupBind,absent] at h
  split at h
  · cases h; simp
  · split at h
    · cases h; simp
    · split at h <;> cases h
      simp

private theorem dataMatched : typeEnv Has initialCtors fempty dataValues dataTypes := by
  obtain ⟨_,bools,exns,lists⟩ := initialGood
  have a : typeCtor initialCtors (.short failName : Name) (0,Stamp.exnStamp 0) ([],[],Texn_num) := ⟨exns.1,rfl⟩
  have b : typeCtor initialCtors (.short nilName : Name) (0,Stamp.typeStamp (lit "[]") 1 0)
      ([lit "'a"],[],Tlist_num) := ⟨lists.1,rfl⟩
  have c : typeCtor initialCtors (.short yesName : Name) (0,Stamp.typeStamp (lit "True") 0 1)
      ([],[],Tbool_num) := ⟨bools.1,rfl⟩
  exact ⟨⟨bindSub (bindSub (bindSub matched.1.1 a) b) c,bindSub (bindSub (bindSub matched.1.2 a) b) c⟩,matched.2⟩

private theorem typedTruth {d} : Typed dataTypes d truth Tbool :=
  .con (names := []) (args := []) (fields := []) (by simp) rfl .nil (by simp [dataTypes,lookupBind])

private theorem typedFail {d t} (free : checkFree (numTvs d) [] t) : Typed dataTypes d fail t :=
  .raise free (.con (names := []) (args := []) (fields := []) (by simp) rfl .nil
    (by simp [dataTypes,lookupBind,show failName ≠ yesName by decide,show failName ≠ nilName by decide]))

private theorem typedNil {d a} (free : checkFree (numTvs d) [] a) : Typed dataTypes d empty (Tlist a) :=
  .con (names := [lit "'a"]) (args := [a]) (fields := []) (by simpa) rfl .nil
    (by simp [dataTypes,lookupBind,show nilName ≠ yesName by decide])

-- The allocation in the test survives the exception in the chosen branch.
private def guarded := Expr.ifE (.letE none refOne truth) fail one

private theorem typedGuarded : Typed dataTypes .empty guarded Tint :=
  .ifE (.letE (.app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ (by simp [Tref,Tint,checkFree])) typedTruth)
    (typedFail (freeLit (.int 1))) .lit

private def exnValue : Val := .con (some (.exnStamp 0)) []

private theorem evalLet (i : Option MLString) (a b : Expr) (s : State Unit) (e : Env) :
    evalOne (.letE i a b) s e = andThen (evalOne a s e) fun t v =>
      evalOne b t {e with v := nsOptBind i v e.v} := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rcases evalOne a s e with ⟨_,_|_⟩ <;> rfl

private theorem evalFn (i : MLString) (b : Expr) (s : State Unit) (e : Env) :
    evalOne (.fn i b) s e = (s,.val (.closure e i b)) := by
  rw [(unfoldClock s _ _).1,layer]

private theorem names : nilName ≠ yesName ∧ failName ≠ yesName ∧ failName ≠ nilName := by decide

private theorem guardedRun : evaluate machine dataValues [guarded] =
    (polyResult.1,.err (.raise exnValue)) := by
  simp [guarded,truth,fail,build,dataValues,values,machine,one,refOne,polyResult,exnValue,
    evaluate,sequence,andThen,evalIf,evalRaise,evalCon,evalLet,evalLit,evalApp,dispatch,applyOp,doApp,doTyped,alloc,
    conCheck,buildConv,asBool,nsOptBind,nsEmpty,nsBind,resolve,search,names.2.1.symm,names.2.2.symm]

private theorem exceptionPreserved :
    ∃ m, StoreOK initialCtors polyResult.1.refs m ∧ Has 0 initialCtors m exnValue Texn := by
  obtain ⟨m,hs,_,_,_,hv⟩ :=
    expression_type_sound Unit initialCtors machine dataValues [guarded] (.err (.raise exnValue))
      polyResult.1 dataTypes .empty [Tint] 0 fempty
      ⟨guardedRun,dataValid,trivial,initialGood,rfl,dataMatched,initialStore,fun no => (no rfl).elim,
        .cons typedGuarded .nil⟩
  exact ⟨m,hs,hv⟩

-- Constructor arguments may be generalized when all of them are values.
private def both := pair empty ident
private def bothTy := Ttup [Tlist (.db 0),generalized]

private theorem constructorScheme :
    ∃ m v, evaluate machine dataValues [both] = (machine,.val [v]) ∧ Has 1 initialCtors m v bothTy := by
  have typed : Typed dataTypes (bindTvar 1 .empty) both bothTy :=
    .tuple (.cons (typedNil (by simp [bindTvar,numTvs,checkFree]))
      (.cons (.fn (by simp [bindTvar,numTvs,checkFree]) (localUse (by simp [lookupLocal]))) .nil))
  have run : evaluate machine dataValues [both] =
      (machine,.val [.con none [.con (some (.typeStamp (lit "[]") 1 0)) [],.closure dataValues x (useName x)]]) := by
    simp [both,pair,empty,ident,build,dataValues,values,evaluate,sequence,andThen,evalCon,evalFn,
      conCheck,buildConv,nsEmpty,nsBind,resolve,search,names.1.symm]
  obtain ⟨m,_,_,_,_,hv⟩ :=
    expression_type_sound Unit initialCtors machine dataValues [both] _ machine dataTypes .empty [bothTy] 1 fempty
      ⟨run,dataValid,trivial,initialGood,rfl,dataMatched,initialStore,by
        simp [Imp,every,both,pair,empty,build,ident,isValue],.cons typed .nil⟩
  exact ⟨m,_,run,(show listRel (Has 1 initialCtors m) [_] [bothTy] from hv).1⟩

example : ¬isValue (pair empty refOne) ∧ ¬isValue truth.raise := by simp [pair,refOne,isValue]

open Lean in
run_cmd do
  for n in [``exceptionPreserved,``constructorScheme,``data_evaluate_log.holds,``data_type_con.holds] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [(``exceptionPreserved,``expression_type_sound),
      (``constructorScheme,``expression_type_sound),(``boolCanonical,``asBoolYes)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"


-- Patterns, guards, handlers and annotations.
private def y := lit "y"
private def int (n : Int) : Expr := .lit (.int n)
private def pint (n : Int) : Pat := .lit (.int n)
private def ptuple (ps : List Pat) : Pat := .con none ps
private def pfail : Pat := .con (some (.short failName)) []
private def triple := Expr.con none [int 7,int 1,int 3]

-- Rows are tried in order. A match without a suitable row raises Bind.
#guard look (.mat seven [(pint 1,none,one),(.var x,none,useName x)]) == (.int 7,0)
#guard look (.mat seven [(pint 1,none,one)]) == (.raised,0)
-- Both sides of an or-pattern bind the same names, in any order.
private def eitherOrder := Pat.or (ptuple [pint 1,.var x,.var y]) (ptuple [pint 7,.var y,.var x])
#guard look (.mat triple [(eitherOrder,none,useName x)]) == (.int 3,0)
#guard look (.mat triple [(eitherOrder,none,useName y)]) == (.int 1,0)
#guard look (.mat one [(.or (.var x) (pint 1),none,one)]) == (.wrong,0)
-- Patterns reach through references and name the matched value.
#guard look (.mat refOne [(.ref (.as (pint 1) x),none,useName x)]) == (.int 1,1)
-- Every row is checked first, even one after a row that matches.
#guard look (.mat one [(.any,none,one),(ptuple [],none,one)]) == (.wrong,0)
#guard look (.mat (pair one one) [(ptuple [.var x,.var x],none,one)]) == (.wrong,0)
-- A failed guard keeps its effects. Later rows see the updated store.
private def updates := Expr.letE (some r) refOne (.mat localRef [
  (.ref (.var x),some (.letE none writeSeven (.con (some (.short (lit "False"))) [])),useName x),
  (.ref (.var x),none,useName x)])
private def falsity : Val := .con (some (.typeStamp (lit "False") 0 0)) []
private def refuse := Expr.letE none writeSeven (useName y)
private def guardRows : Rows := [(.ref (.var x),some refuse,useName x),(.ref (.var x),none,useName x)]
#guard look updates == (.wrong,1) -- False is not in scope here.
#guard match evaluate machine {dataValues with v := nsBind y falsity dataValues.v}
    [.letE (some r) refOne (.mat localRef guardRows)] with
  | (s,.val [.lit (.int 7)]) => s.refs.length == 1
  | _ => false
#guard look (.mat one [(.any,some truth,one),(.any,none,seven)]) == (.int 1,0)
#guard look (.mat one [(.any,some one,one)]) == (.wrong,0)
-- A handler sees exceptions only, and passes on those that it does not match.
#guard look (.handle fail [(pfail,none,seven)]) == (.int 7,0)
#guard look (.handle one [(pfail,none,seven)]) == (.int 1,0)
#guard look (.handle (.raise one) [(pint 7,none,seven)]) == (.other,0)
#guard look (.handle (.letE none refOne fail) [(pfail,none,seven)]) == (.int 7,1)
#guard look (.handle effect [(.any,none,seven)]) (clock := 0) == (.other,1)
-- Annotations and locations do not change the result.
#guard look (.typed (.located one (.span (1,2) (3,4))) (.app [] (.short (lit "int")))) == (.int 1,0)

-- Words have no run-time comparison, but their patterns have the HOL4 meaning.
example (e : Names (Nat × Stamp)) (s : Memory Val) (w : Byte) :
    pmatch e s (.lit (.word8 w)) (.lit (.word8 w)) [] = .hit [] := by
  simp [matchLit,Lib.cond]

example {n g t bs} : ¬TypedPat n g (.or (.var x) .any) t bs := by
  intro h
  cases h with
  | or p q nd same =>
    cases p
    cases q
    exact absurd same.length_eq (by simp)

example {n g w t bs} : ¬TypedPat n g (.lit (.float64 w)) t bs := by
  intro h
  cases h with
  | lit h => exact h

private def rescued := Expr.handle guarded [(pfail,none,seven)]

private theorem typedRescued : Typed dataTypes .empty rescued Tint :=
  .handle typedGuarded (by simp) (.cons (bs := []) (by simp [pfail,patNames,patsNames])
    (.con (names := []) (args := []) (fields := []) (by simp) rfl .nil
      (by simp [dataTypes,lookupBind,names.2.1,names.2.2])) nofun .lit .nil)

private theorem rescuedRun : evaluate machine dataValues [rescued] =
    (polyResult.1,.val [.lit (.int 7)]) := by
  have failed : evalOne guarded machine dataValues = (polyResult.1,.err (.raise exnValue)) := by
    have run := guardedRun
    rw [single] at run
    rcases h : evalOne guarded machine dataValues with ⟨s,v|err⟩ <;> rw [h] at run <;>
      simp only [listResult,Prod.mk.injEq,reduceCtorEq,and_false] at run
    obtain ⟨rfl,eq⟩ := run
    rw [Result.err.inj eq]
  rw [single,rescued,evalHandle,failed]
  simp [raiseOr,canMatch,pfail,exnValue,dataValues,pmatch,pmatchList,sameType,Match.sane,nsBind,resolve,search,
    rowsPlain,patNames,patsNames,seven,evalLit,names.2.1.symm,names.2.2.symm,nsEmpty,values,listResult]

private theorem handlerPreserved :
    ∃ m, StoreOK initialCtors polyResult.1.refs m ∧ Has 0 initialCtors m (.lit (.int 7)) Tint := by
  obtain ⟨m,hs,_,_,_,hv⟩ :=
    (exp_type_sound Unit initialCtors).1 machine dataValues [rescued] (.val [.lit (.int 7)])
      polyResult.1 dataTypes .empty [Tint] 0 fempty
      ⟨rescuedRun,dataValid,trivial,initialGood,rfl,dataMatched,initialStore,fun no => (no rfl).elim,
        .cons typedRescued .nil⟩
  exact ⟨m,hs,(show listRel (Has 0 initialCtors m) [.lit (.int 7)] [Tint] from hv).1⟩

-- A pattern variable bound to a polymorphic value can be used at an instance.
private def polyRows : Rows := [(.var x,none,useName x)]
private def nilValue : Val := .con (some (.typeStamp (lit "[]") 1 0)) []

private theorem polyRowsTyped :
    typePes 1 1 dataTypes .empty polyRows (Tlist (.db 0)) (Tlist Tint) := by
  refine List.forall_mem_cons.mpr ⟨?_,nofun⟩
  refine ⟨[(x,Tlist (.db 0))],by simp [patNames],.var (by simp [Tlist,checkFree]),nofun,?_⟩
  have entry : lookupVar (.short x) (bindVars 1 [(x,Tlist (.db 0))] .empty) dataTypes =
      some (1,Tlist (.db 0)) := by
    simp [bindVars,lookupVar,lookupE,localLookup,shiftClosed 1 0 (Tlist (.db 0))
      (by simp [Tlist,checkFree]),Lib.optionCase]
  simpa [Tlist,Tint,Ref.instantiate,Lib.el,Lib.hd,useName] using
    (Typed.var (args := [Tint]) rfl (by simp [Tint,checkFree]) entry)

private theorem rowsPreserved : ∃ m, Has 1 initialCtors m nilValue (Tlist Tint) := by
  have run : evaluateMatch machine dataValues nilValue polyRows exnValue = (machine,.val [nilValue]) := by
    simp [evaluateMatch,polyRows,rowsPlain,patNames,pmatch,useName,evalVar,extend,fromList,nsAppend,
      dataValues,values,nsEmpty,resolve,search,listResult]
  have hv : Has 1 initialCtors fempty nilValue (Tlist (.db 0)) :=
    roll (.con (names := [lit "'a"]) (fields := []) ⟨by simp [checkFree],rfl,trivial,initialGood.2.2.2.1⟩)
  have hx : Has 0 initialCtors fempty exnValue Texn := bindException initialGood
  obtain ⟨m,_,_,_,_,typed⟩ :=
    (exp_type_sound Unit initialCtors).2 machine dataValues nilValue polyRows exnValue (.val [nilValue])
      machine dataTypes .empty (Tlist (.db 0)) (Tlist Tint) 1 fempty
      ⟨run,dataValid,trivial,initialGood,rfl,dataMatched,initialStore,hv,hx,polyRowsTyped⟩
  exact ⟨m,typed⟩

open Lean in
run_cmd do
  for n in [``handlerPreserved,``rowsPreserved,``pat_type_sound.holds,``exp_type_sound.holds,
      ``pmatch_def.holds,``type_p_ind.holds] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [(``handlerPreserved,``exp_type_sound), (``rowsPreserved,``exp_type_sound),
      (``exp_type_sound,``evaluateMatchSound), (``pat_type_sound,``TypedPat.sound)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"


-- Opened modules and shape assertions.
private def consName := lit "::"
private def modM := lit "M"
private def modN := lit "N"
private def subV : Names Val := .bind [(y,.lit (.int 3))] []
private def subT : ValEnv := .bind [(y,(0,Tint))] []
private def modV : Names Val := .bind [(x,.lit (.int 7))] [(modN,subV)]
private def modT : ValEnv := .bind [(x,(0,Tint))] [(modN,subT)]
private def listC : Names (Nat × Stamp) :=
  nsBind consName (2,.typeStamp consName 1 1) dataValues.c
private def listCT : CtorEnv :=
  nsBind consName ([lit "'a"],[.var (lit "'a"),Tlist (.var (lit "'a"))],Tlist_num) dataTypes.c
private def modC : Names (Nat × Stamp) := .bind listC.1 [(modN,nsEmpty)]
private def modCT : CtorEnv := .bind listCT.1 [(modN,nsEmpty)]
private def modAbbrev : AbbrevEnv := .bind [] [(modN,nsEmpty)]
private def openValues : Env := ⟨.bind [] [(modM,modV)],.bind listC.1 [(modM,modC)]⟩
private def openTypesEnv : TypeEnv := ⟨.bind [] [(modM,modT)],.bind listCT.1 [(modM,modCT)],.bind [] [(modM,modAbbrev)]⟩

private def consExpr (a b : Expr) := build consName [a,b]
private def lookOpen (e : Expr) : Seen × Nat :=
  match evaluate (ticks 9) openValues [e] with
  | (s,.val [.lit (.int i)]) => (.int i,s.refs.length)
  | (s,.val [v]) => (((asBool v).map Seen.bool).getD .other,s.refs.length)
  | (s,.err (.raise (.con (some (.exnStamp 0)) []))) => (.raised,s.refs.length)
  | (s,.err (.abort .typeError)) => (.wrong,s.refs.length)
  | (s,_) => (.other,s.refs.length)

-- Opening a module shadows local variables of the same name and exposes submodules.
#guard lookOpen (.letE (some x) refOne (.openE [modM] (useName x))) == (.int 7,1)
#guard lookOpen (.openE [modM,modN] (useName y)) == (.int 3,0)
#guard lookOpen (.letE (some r) refOne (.openE [modM] readRef)) == (.int 1,1)
#guard lookOpen (.openE [] one) == (.wrong,0)
#guard lookOpen (.openE [modN] one) == (.wrong,0)

-- Shape assertions succeed for matching values and reject mismatches with a type error.
#guard lookOpen (.assert one (.prim .int)) == (.int 1,0)
#guard lookOpen (.assert truth (.prim .bool)) == (.bool true,0)
#guard lookOpen (.assert one (.prim .bool)) == (.wrong,0)
#guard lookOpen (.assert one .any) == (.int 1,0)
#guard lookOpen (.assert empty (.con (.short nilName))) == (.other,0)
#guard lookOpen (.assert truth (.con (.short nilName))) == (.wrong,0)
#guard lookOpen (.assert (pair one truth) (.tuple [.prim .int,.prim .bool])) == (.other,0)
#guard lookOpen (.assert (pair one one) (.tuple [.prim .int,.prim .bool])) == (.wrong,0)
#guard lookOpen (.assert empty (.list (.prim .int))) == (.other,0)
#guard lookOpen (.assert (consExpr one empty) (.list (.prim .int))) == (.other,0)
#guard lookOpen (.assert (consExpr truth empty) (.list (.prim .int))) == (.wrong,0)
#guard lookOpen (.assert refOne (.prim .bool)) == (.wrong,1)
#guard lookOpen (.assert fail (.prim .int)) == (.raised,0)

example : isValue (.openE [modM] ident) ∧ ¬isValue (.assert one .any) := by
  simp [ident,one,isValue]

private theorem liftAll {p : A → Prop} {xs : List (MLString × A)} {m : MLString} {inner : Names A}
    (h1 : nsAll (fun _ => p) (.bind xs [] : Names A)) (h2 : nsAll (fun _ => p) inner) :
    nsAll (fun _ => p) (.bind xs [(m,inner)]) := by
  intro i v h
  cases i with
  | short k => exact h1 (.short k) v h
  | long n j =>
    simp only [nsLookup,Lib.lookup,Lib.optionCase] at h
    by_cases eq : m = n
    · subst n; simp only [ite_true] at h; exact h2 j v h
    · simp [eq] at h

private theorem liftSub {r : A → B → Prop} {xs : List (MLString × A)} {ys : List (MLString × B)}
    {m : MLString} {a : Names A} {b : Names B}
    (top : nsSub (fun _ => r) (.bind xs [] : Names A) (.bind ys [] : Names B))
    (sub : nsSub (fun _ => r) a b) :
    nsSub (fun _ => r) (.bind xs [(m,a)]) (.bind ys [(m,b)]) := by
  constructor
  · intro i v h
    cases i with
    | short k => exact top.1 (.short k) v h
    | long n j =>
      simp only [nsLookup,Lib.lookup,Lib.optionCase] at h ⊢
      by_cases eq : m = n
      · subst n; simp only [ite_true] at h ⊢; exact sub.1 j v h
      · simp [eq] at h
  · intro path e
    cases path with
    | nil => simp [nsLookupMod] at e
    | cons n p =>
      simp only [nsLookupMod,Lib.lookup,Lib.optionCase] at e ⊢
      by_cases eq : m = n
      · subst n; simp only [ite_true] at e ⊢; exact sub.2 p e
      · simp [eq]

private theorem liftAll2 {r : A → B → Prop} {xs : List (MLString × A)} {ys : List (MLString × B)}
    {m : MLString} {a : Names A} {b : Names B}
    (top : nsAll2 (fun _ => r) (.bind xs [] : Names A) (.bind ys [] : Names B))
    (sub : nsAll2 (fun _ => r) a b) :
    nsAll2 (fun _ => r) (.bind xs [(m,a)]) (.bind ys [(m,b)]) :=
  ⟨liftSub top.1 sub.1,liftSub top.2 sub.2⟩

private theorem listCTValid : okCtors listCT := by
  intro i p h
  simp only [listCT,dataTypes,types,lookupBind,absent] at h
  split at h
  · cases h; simp [Tlist,checkFree]
  · split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · split at h <;> cases h
        simp

private theorem openValid : okEnv openTypesEnv := by
  have subOK : nsAll (fun _ (p : Nat × Ty) => checkFree p.1 [] p.2) subT := by
    intro i p h
    cases i with
    | short k =>
      simp only [subT,nsLookup,Lib.lookup] at h
      split at h <;> cases h
      simp [Tint,checkFree]
    | long => simp [subT,nsLookup,Lib.lookup,Lib.optionCase] at h
  have topModOK : nsAll (fun _ (p : Nat × Ty) => checkFree p.1 [] p.2) (.bind [(x,(0,Tint))] [] : ValEnv) := by
    intro i p h
    cases i with
    | short k =>
      simp only [nsLookup,Lib.lookup] at h
      split at h <;> cases h
      simp [Tint,checkFree]
    | long => simp [nsLookup,Lib.lookup,Lib.optionCase] at h
  have emptyOK {A : Type} (P : A → Prop) : nsAll (fun _ => P) (nsEmpty : Names A) := fun i _ h => by
    rw [absent] at h; cases h
  have listCBase : okCtors (.bind listCT.1 []) := listCTValid
  have modCTOK : okCtors modCT := liftAll listCBase (emptyOK _)
  refine ⟨liftAll (emptyOK _) (liftAll topModOK subOK),liftAll listCBase modCTOK,
    liftAll (emptyOK _) (liftAll (emptyOK _) (emptyOK _))⟩

private theorem listCMatched : nsAll2 (typeCtor initialCtors) listC listCT := by
  have c : typeCtor initialCtors (.short consName : Name) (2,Stamp.typeStamp consName 1 1)
      ([lit "'a"],[.var (lit "'a"),Tlist (.var (lit "'a"))],Tlist_num) :=
    ⟨initialGood.2.2.2.2.1,rfl⟩
  exact ⟨bindSub dataMatched.1.1 c,bindSub dataMatched.1.2 c⟩

private theorem openMatched : typeEnv Has initialCtors fempty openValues openTypesEnv := by
  have subMatch : nsAll2 (fun _ v (p : Nat × Ty) => Has p.1 initialCtors fempty v p.2) subV subT := by
    have h3 : Has 0 initialCtors fempty (.lit (.int 3)) Tint := roll .int
    exact ⟨bindSub matched.2.1 h3,bindSub matched.2.2 h3⟩
  have topModMatch : nsAll2 (fun _ v (p : Nat × Ty) => Has p.1 initialCtors fempty v p.2)
      (.bind [(x,.lit (.int 7))] [] : Names Val) (.bind [(x,(0,Tint))] [] : ValEnv) := by
    have h7 : Has 0 initialCtors fempty (.lit (.int 7)) Tint := roll .int
    exact ⟨bindSub matched.2.1 h7,bindSub matched.2.2 h7⟩
  have modMatch : nsAll2 (fun _ v (p : Nat × Ty) => Has p.1 initialCtors fempty v p.2) modV modT :=
    liftAll2 topModMatch subMatch
  have listCBase : nsAll2 (fun _ => typeCtor initialCtors ())
      (.bind listC.1 [] : Names (Nat × Stamp)) (.bind listCT.1 [] : CtorEnv) := listCMatched
  have modCMatch : nsAll2 (fun _ => typeCtor initialCtors ()) modC modCT :=
    liftAll2 listCBase (emptyMatch _)
  exact ⟨liftAll2 listCBase modCMatch,liftAll2 (emptyMatch _) modMatch⟩

-- Opening M hides a local variable x : int ref behind M.x : int.
private def shadowedOpen : Expr := .letE (some x) refOne (.openE [modM] (useName x))

private theorem typedShadowedOpen : Typed openTypesEnv .empty shadowedOpen Tint := by
  have allocTy : Typed openTypesEnv .empty refOne (Tref Tint) :=
    .app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ (by simp [Tref,Tint,checkFree])
  have opened : openTypes [modM] openTypesEnv = some ⟨modT,modCT,modAbbrev⟩ := by
    simp [openTypes,openTypesEnv,nsOpen,Lib.cond,nsLookupMod,Lib.lookup,Lib.optionCase]
  refine .letE allocTy (.openE opened ?_)
  have hidesX : hides modT x := by simp [hides,modT,nsLookup,Lib.lookup]
  have masked : mask (hides modT) (optBind (some x) 0 (Tref Tint) .empty) = .empty := by
    simp [optBind,mask,hidesX,Lib.cond]
  rw [masked]
  exact localUse (by simp [extendTypes,openTypesEnv,lookupVar,lookupE,localLookup,Lib.optionCase,
    nsAppend,modT,nsLookup,Lib.lookup])

private theorem shadowedOpenRun : evaluate machine openValues [shadowedOpen] =
    (polyResult.1,.val [.lit (.int 7)]) := by
  simp [shadowedOpen,refOne,one,useName,openValues,modV,machine,polyResult,
    evaluate,sequence,andThen,evalLet,evalApp,evalOpen,evalVar,evalLit,dispatch,applyOp,doApp,doTyped,alloc,
    openEnv,openModule,enter,extendEnv,nsOptBind,nsAppend,nsBind,Lib.optionCase,resolve,search]

private theorem openPreserved :
    ∃ m, StoreOK initialCtors polyResult.1.refs m ∧ Has 0 initialCtors m (.lit (.int 7)) Tint := by
  obtain ⟨m,hs,_,_,_,hv⟩ :=
    (exp_type_sound Unit initialCtors).1 machine openValues [shadowedOpen] (.val [.lit (.int 7)])
      polyResult.1 openTypesEnv .empty [Tint] 0 fempty
      ⟨shadowedOpenRun,openValid,trivial,initialGood,rfl,openMatched,initialStore,fun no => (no rfl).elim,
        .cons typedShadowedOpen .nil⟩
  exact ⟨m,hs,(show listRel (Has 0 initialCtors m) [.lit (.int 7)] [Tint] from hv).1⟩

-- A list assertion preserves store typing and is certified by shape_type_sound.
private def listAssert : Expr := .assert (.letE none refOne (consExpr one empty)) (.list (.prim .int))
private def singleList : Val := .con (some (.typeStamp consName 1 1)) [.lit (.int 1),nilValue]

private theorem typedListAssert : Typed openTypesEnv .empty listAssert (Tlist Tint) := by
  have allocTy : Typed openTypesEnv .empty refOne (Tref Tint) :=
    .app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ (by simp [Tref,Tint,checkFree])
  have nilTy : Typed openTypesEnv .empty empty (Tlist Tint) :=
    .con (names := [lit "'a"]) (args := [Tint]) (fields := []) (by simp [Tint,checkFree]) rfl .nil
      (by simp [openTypesEnv,listCT,dataTypes,types,nsEmpty,nsLookup,nsBind,Lib.lookup,names.1.symm,
        show consName ≠ nilName by decide])
  have consTy : Typed openTypesEnv .empty (consExpr one empty) (Tlist Tint) := by
    refine .con (names := [lit "'a"]) (args := [Tint]) (fields := [.var (lit "'a"),Tlist (.var (lit "'a"))])
      (by simp [Tint,checkFree]) rfl ?_ (by simp [openTypesEnv,listCT,dataTypes,types,nsEmpty,nsLookup,nsBind,Lib.lookup])
    rw [listFields]
    exact .cons .lit (.cons nilTy .nil)
  exact .assert (.letE allocTy consTy) ⟨Tint,rfl,by simp [typeShape,primType]⟩

private theorem listAssertRun : evaluate machine openValues [listAssert] =
    (polyResult.1,.val [singleList]) := by
  simp [listAssert,consExpr,empty,build,refOne,one,openValues,listC,dataValues,values,machine,polyResult,
    singleList,nilValue,consName,evaluate,sequence,andThen,evalAssert,evalLet,evalCon,evalApp,evalLit,
    dispatch,applyOp,doApp,doTyped,alloc,conCheck,buildConv,checkShape,shapeHolds,toList,checkPrim,nsOptBind,
    nsBind,nsEmpty,resolve,search,names.1.symm,show lit "::" ≠ nilName by decide]

private theorem assertPreserved :
    ∃ m, StoreOK initialCtors polyResult.1.refs m ∧ Has 0 initialCtors m singleList (Tlist Tint) := by
  obtain ⟨m,hs,_,_,_,hv⟩ :=
    (exp_type_sound Unit initialCtors).1 machine openValues [listAssert] (.val [singleList])
      polyResult.1 openTypesEnv .empty [Tlist Tint] 0 fempty
      ⟨listAssertRun,openValid,trivial,initialGood,rfl,openMatched,initialStore,fun no => (no rfl).elim,
        .cons typedListAssert .nil⟩
  exact ⟨m,hs,(show listRel (Has 0 initialCtors m) [singleList] [Tlist Tint] from hv).1⟩

private theorem shapeChecked : checkShape openValues.c (.list (.prim .int)) singleList := by
  have hNil : Has 0 initialCtors fempty nilValue (Tlist Tint) :=
    roll (.con (names := [lit "'a"]) (fields := []) ⟨by simp [Tint,checkFree],rfl,trivial,initialGood.2.2.2.1⟩)
  have hCons : Has 0 initialCtors fempty singleList (Tlist Tint) :=
    roll (.con (names := [lit "'a"]) (fields := [.var (lit "'a"),Tlist (.var (lit "'a"))])
      ⟨by simp [Tint,checkFree],rfl,by rw [listFields]; exact ⟨roll .int,hNil,trivial⟩,initialGood.2.2.2.2.1⟩)
  exact shape_type_sound.1 0 openTypesEnv (.list (.prim .int)) (Tlist Tint)
    ⟨Tint,rfl,by simp [typeShape,primType]⟩ openValues.c initialCtors fempty [] singleList
    ⟨initialGood.1,initialGood.2.1,initialGood.2.2.2,openMatched.1,initialStore,hCons⟩

open Lean in
run_cmd do
  for n in [``openPreserved,``assertPreserved,``shapeChecked,``shape_type_sound.holds,
      ``type_e_ind.holds,``type_e_cases.holds,``exp_induction.holds,
      ``open_evaluate_open.holds,``open_evaluate_assert.holds] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [(``openPreserved,``exp_type_sound), (``assertPreserved,``exp_type_sound),
      (``shapeChecked,``shape_type_sound), (``shape_type_sound,``shapeSound)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"


-- Collection, string, core byte-array, equality, pointer-equality and GC operators.
private def strE (s : String) : Expr := .lit (.str (lit s))
private def charE (c : UInt8) : Expr := .lit (.char c)
private def zeroByte : Byte := fun _ => False
private def oneByte : Byte := fun _ => True
private def w8E (w : Byte) : Expr := .lit (.word8 w)
private def listE (xs : List Expr) : Expr := xs.foldr consExpr empty

private def raisedSubscript (e : Expr) : Bool :=
  match evaluate (ticks 9) openValues [e] with
  | (_, .err (.raise (.con (some (.exnStamp 3)) []))) => true
  | _ => false

private def vec17 : Expr := .app .vfromList [.app .listAppend [listE [one],listE [seven]]]
#guard lookOpen (.app .vlength [vec17]) == (.int 2,0)
#guard lookOpen (.app .vsub [vec17,int 0]) == (.int 1,0)
#guard lookOpen (.app .vsub [vec17,int 1]) == (.int 7,0)
#guard raisedSubscript (.app .vsub [vec17,int (-1)])
#guard raisedSubscript (.app .vsub [vec17,int 2])
#guard lookOpen (.app .vsub [.app .copyVecVec [vec17,int 1,int 1],int 0]) == (.int 7,0)
#guard raisedSubscript (.app .copyVecVec [vec17,int 2,int 1])
#guard raisedSubscript (.app .copyVecVec [vec17,int (-1),int 1])

-- Arrays, in-place update and array/vector copies.
private def arrName := lit "a"
private def arr2Name := lit "b"
private def arrVar := useName arrName
private def arr2Var := useName arr2Name
#guard lookOpen (.letE (some arrName) (.app .aalloc [int 3,seven])
  (.letE none (.app .aupdate [arrVar,int 1,one]) (.app .asub [arrVar,int 1]))) == (.int 1,1)
#guard lookOpen (.letE (some arrName) (.app .aalloc [int 3,seven]) (.app .alength [arrVar])) == (.int 3,1)
#guard raisedSubscript (.app .aalloc [int (-1),seven])
#guard raisedSubscript (.letE (some arrName) (.app .aalloc [int 2,seven]) (.app .asub [arrVar,int 2]))
#guard lookOpen (.letE (some arrName) (.app .aallocEmpty [.con none []]) (.app .alength [arrVar])) == (.int 0,1)
#guard raisedSubscript (.letE (some arrName) (.app .aallocEmpty [.con none []]) (.app .asub [arrVar,int 0]))
#guard lookOpen (.letE (some arrName) (.app .aalloc [int 3,int 0])
  (.letE none (.app .copyVecArr [vec17,int 0,int 2,arrVar,int 1]) (.app .asub [arrVar,int 2]))) == (.int 7,1)
#guard lookOpen (.letE (some arrName) (.app .aalloc [int 3,seven])
  (.letE none (.app .aupdate [arrVar,int 1,one])
    (.app .vsub [.app .copyArrVec [arrVar,int 1,int 2],int 0]))) == (.int 1,1)
#guard lookOpen (.letE (some arrName) (.app .aalloc [int 2,one])
  (.letE (some arr2Name) (.app .aalloc [int 3,seven])
    (.letE none (.app .copyArrArr [arrVar,int 0,int 2,arr2Var,int 1]) (.app .asub [arr2Var,int 1])))) == (.int 1,2)

-- Strings, slicing, scanning and implode/explode round-trip.
#guard lookOpen (.app .strlen [strE "abcd"]) == (.int 4,0)
#guard match evaluate (ticks 9) openValues [.app .strsub [strE "abcd",int 2]] with
  | (_, .val [.lit (.char c)]) => c == 99
  | _ => false
#guard raisedSubscript (.app .strsub [strE "abcd",int 4])
#guard raisedSubscript (.app .strsub [strE "abcd",int (-1)])
#guard lookOpen (.app .strlen [.app .strcat [listE [strE "ab",strE "cd"]]]) == (.int 4,0)
#guard match evaluate (ticks 9) openValues [.app .strsub [.app .copyStrStr [strE "abcd",int 1,int 2],int 0]] with
  | (_, .val [.lit (.char c)]) => c == 98
  | _ => false
#guard match evaluate (ticks 9) openValues [.app .strsub [.app .implode [.app .explode [strE "ab"]],int 1]] with
  | (_, .val [.lit (.char c)]) => c == 98
  | _ => false
#guard lookOpen (.app .strScanEq [int 0,int 4,charE 99,strE "abcd"]) == (.int 2,0)
#guard lookOpen (.app .strScanEq [int 0,int 4,charE 122,strE "abcd"]) == (.int 4,0)
#guard lookOpen (.app .strScanNeq [int 0,int 4,charE 97,strE "aabc"]) == (.int 2,0)
#guard lookOpen (.app .strScanEq [int 3,int 1,charE 97,strE "abcd"]) == (.int 1,0)
#guard raisedSubscript (.app .strScanEq [int 0,int 5,charE 97,strE "abcd"])

-- Core Word8Array operations and ConfigGC.
#guard lookOpen (.letE (some arrName) (.app .aw8alloc [int 3,w8E zeroByte]) (.app .aw8length [arrVar])) == (.int 3,1)
#guard match evaluate (ticks 9) openValues
    [.letE (some arrName) (.app .aw8alloc [int 2,w8E zeroByte])
      (.letE none (.app .aw8update [arrVar,int 1,w8E oneByte]) (.app .aw8sub [arrVar,int 1]))] with
  | (s,.val [.lit (.word8 _)]) => s.refs.length == 1
  | _ => false
#guard raisedSubscript (.letE (some arrName) (.app .aw8alloc [int 2,w8E zeroByte]) (.app .aw8sub [arrVar,int 2]))
#guard match evaluate (ticks 9) openValues
    [.letE (some arrName) (.app .aw8alloc [int 2,w8E oneByte])
      (.letE (some arr2Name) (.app .aw8alloc [int 3,w8E zeroByte])
        (.app .copyAw8Aw8 [arrVar,int 0,int 2,arr2Var,int 1]))] with
  | (s,.val [.con none []]) => s.refs.length == 2
  | _ => false
#guard match evaluate (ticks 9) openValues [.app .configGC [one,seven]] with
  | (s,.val [.con none []]) => s.refs.length == 0
  | _ => false

-- Polymorphic equality and pointer-equality oracle shifting.
#guard lookOpen (.app .equality [seven,seven]) == (.bool true,0)
#guard lookOpen (.app .equality [one,seven]) == (.bool false,0)
#guard lookOpen (.app .equality [strE "ab",strE "ab"]) == (.bool true,0)
#guard lookOpen (.app .equality [ident,.fn x one]) == (.bool true,0)
#guard lookOpen (.app .equality [vec17,vec17]) == (.bool true,0)
#guard lookOpen (.app .equality [listE [one],listE [seven]]) == (.bool false,0)
#guard lookOpen (.app .equality [one,strE "a"]) == (.wrong,0)
#guard lookOpen (.app .ptrEq [one,one]) == (.bool true,0)
#guard lookOpen (.app .ptrEq [one,seven]) == (.bool false,0)

private def alternatingMachine : State Unit := {machine with ptrEq := fun _ j => j % 2 == 0}
#guard match evaluate alternatingMachine openValues [.app .ptrEq [one,one],.app .ptrEq [one,one]] with
  | (s,.val [v1,v2]) => asBool v1 == some true && asBool v2 == some false && s.ptrEq 0 0 == true
  | _ => false

-- Byte-array scanning compares opaque Word8 predicates in the kernel.
example : doApp ([.bytes [zeroByte,oneByte,zeroByte]],machine.ffi) .aw8ScanEq
    [.lit (.int 0),.lit (.int 3),.lit (.word8 oneByte),.loc True 0] =
    some (([.bytes [zeroByte,oneByte,zeroByte]],machine.ffi),.val (.lit (.int 1))) := by
  have ne : zeroByte ≠ oneByte := fun h => by
    have := congrFun h (Quot.mk _ (.inl (.inl (.inl ()))))
    simp [zeroByte,oneByte] at this
  have h0 : checkProp (zeroByte = oneByte) = false :=
    Bool.eq_false_iff.mpr fun h => ne ((checkPropIff _).mp h)
  simp [doApp,doTyped,CakeML.lookup,splitP,h0]

-- Integer arithmetic. Div and Mod round down or towards zero.
private def arith (o : Arith) (a b : Int) := lookOpen (.app (.arith o .int) [int a,int b])
private def raisedBy (k : Nat) (e : Expr) : Bool :=
  match evaluate (ticks 9) openValues [e] with
  | (_, .err (.raise (.con (some (.exnStamp i)) []))) => i == k
  | _ => false

#guard arith .add 5 7 == (.int 12,0)
#guard arith .sub 5 7 == (.int (-2),0)
#guard arith .mul (-5) 7 == (.int (-35),0)
#guard [7,-7].flatMap (fun a => [2,-2].map fun b => arith (.div .down) a b) ==
  [(.int 3,0),(.int (-4),0),(.int (-4),0),(.int 3,0)]
#guard [7,-7].flatMap (fun a => [2,-2].map fun b => arith (.mod .down) a b) ==
  [(.int 1,0),(.int (-1),0),(.int 1,0),(.int (-1),0)]
#guard [7,-7].flatMap (fun a => [2,-2].map fun b => arith (.div .towardZero) a b) ==
  [(.int 3,0),(.int (-3),0),(.int (-3),0),(.int 3,0)]
#guard [7,-7].flatMap (fun a => [2,-2].map fun b => arith (.mod .towardZero) a b) ==
  [(.int 1,0),(.int 1,0),(.int (-1),0),(.int (-1),0)]
#guard [Arith.div .down,.mod .down,.div .towardZero,.mod .towardZero].all fun o =>
  raisedBy 2 (.app (.arith o .int) [one,int 0])

-- Negative integers behave as infinite two's complement bit strings.
#guard arith .and (-4) 7 == (.int 4,0)
#guard arith .or (-4) 1 == (.int (-3),0)
#guard arith .xor (-1) 5 == (.int (-6),0)
#guard arith .and 12 10 == (.int 8,0)
#guard arith (.shift .left) 3 4 == (.int 48,0)
#guard arith (.shift .right) 48 4 == (.wrong,0)
#guard lookOpen (.app (.arith .not .bool) [.app .equality [one,one]]) == (.bool false,0)
#guard lookOpen (.app (.arith .add .int) [one]) == (.wrong,0)
#guard lookOpen (.app (.arith .add .int) [one,strE "a"]) == (.wrong,0)
#guard lookOpen (.app (.arith .add .char) [charE 1,charE 2]) == (.wrong,0)

-- Characters convert to integers and back. Values outside 0..255 raise Chr.
#guard lookOpen (.app (.convert .char .int) [charE 200]) == (.int 200,0)
#guard lookOpen (.app (.convert .char .int) [.app (.convert .int .char) [int 65]]) == (.int 65,0)
#guard raisedBy 1 (.app (.convert .int .char) [int 256])
#guard raisedBy 1 (.app (.convert .int .char) [int (-1)])
#guard lookOpen (.app (.convert .int .str) [one]) == (.wrong,0)

-- Compare orders strings as in a dictionary, AltCompare by length first.
#guard [Order.lt,.gt,.le,.ge].map (fun o => lookOpen (.app (.test (.compare o) .int) [int 3,int 3])) ==
  [(.bool false,0),(.bool false,0),(.bool true,0),(.bool true,0)]
#guard lookOpen (.app (.test (.compare .lt) .int) [int (-5),int 3]) == (.bool true,0)
#guard lookOpen (.app (.test (.compare .lt) .char) [charE 97,charE 98]) == (.bool true,0)
#guard lookOpen (.app (.test (.compare .lt) .str) [strE "ab",strE "b"]) == (.bool true,0)
#guard lookOpen (.app (.test (.altCompare .lt) .str) [strE "ab",strE "b"]) == (.bool false,0)
#guard lookOpen (.app (.test (.altCompare .gt) .str) [strE "ab",strE "b"]) == (.bool true,0)
#guard lookOpen (.app (.test .equal .str) [strE "ab",strE "ab"]) == (.bool true,0)
#guard lookOpen (.app (.test .equal .int) [one,seven]) == (.bool false,0)
#guard lookOpen (.app (.test (.compare .lt) .bool) [.app .equality [one,one],.app .equality [one,one]]) == (.wrong,0)
#guard lookOpen (.app (.test (.altCompare .lt) .int) [one,seven]) == (.wrong,0)

-- Structural comparison yields -1, 0 or 1. Functions compare equal.
#guard lookOpen (.app .polyCompare [one,seven]) == (.int (-1),0)
#guard lookOpen (.app .polyCompare [listE [one,seven],listE [one,one]]) == (.int 1,0)
#guard lookOpen (.app .polyCompare [listE [],listE [one]]) == (.int (-1),0)
#guard lookOpen (.app .polyCompare [vec17,vec17]) == (.int 0,0)
#guard lookOpen (.app .polyCompare [ident,.fn x one]) == (.int 0,0)
#guard lookOpen (.app .polyCompare [one,strE "a"]) == (.wrong,0)

-- A bit index selects byte i / 8. Only the bounds can be run, since bytes are propositions.
private def bytes (n : Int) (e : Expr) : Expr := .letE (some arrName) (.app .aw8alloc [int n,w8E zeroByte]) e
#guard raisedSubscript (bytes 2 (.app .aw8subBit [arrVar,int 16]))
#guard raisedSubscript (bytes 2 (.app .aw8subBit [arrVar,int (-1)]))
#guard raisedSubscript (bytes 2 (.app .aw8updateBit [arrVar,int 16,.app .equality [one,one]]))
#guard lookOpen (bytes 2 (.app .aw8updateBit [arrVar,int 15,.app .equality [one,one]])) == (.other,1)
#guard lookOpen (bytes 2 (.app .aw8updateBit [arrVar,int 15,one])) == (.wrong,1)
#guard raisedSubscript (bytes 0 (.app .copyStrAw8 [strE "ab",int 1,int 2,arrVar,int 0]))
#guard raisedSubscript (bytes 2 (.app .copyAw8Str [arrVar,int 1,int 2]))
#guard lookOpen (.app .strlen [bytes 2 (.app .copyAw8Str [arrVar,int 2,int 0])]) == (.int 0,1)

-- An oracle may answer, answer with the wrong length, or stop the program.
private def foreignCall (name : String) := bytes 3 (.app (.ffi (lit name)) [strE "conf",arrVar])
private def foreign (oracle : Channel → Unit → List Byte → List Byte → Answer Unit) (name : String) :=
  let (s,r) := evaluate {ticks 9 with ffi := ⟨oracle,(),[]⟩} openValues [foreignCall name]
  let log := s.ffi.events.map fun (e : Event) => (e.config.length,e.bytes.length)
  match r with
  | .val [.con none []] => some (log,none)
  | .err (.abort (.ffi e)) => some (log,some e.outcome)
  | _ => none
#guard (foreign (fun _ u _ ws => .back u ws) "print" matches some ([(4,3)],none))
#guard (foreign (fun _ u _ _ => .back u []) "print" matches some ([],some .failed))
#guard (foreign (fun _ _ _ _ => .final .diverged) "print" matches some ([],some .diverged))
-- The empty name never reaches the oracle.
#guard (foreign (fun _ _ _ _ => .final .diverged) "" matches some ([],none))

-- Words have the expected width and bits.
example : Words.size (Twice (Twice (Twice Unit))) = 8 := by
  have unit : Lib.finite fun _ : Unit => True := ⟨[()],fun _ _ => by simp⟩
  have two := Words.finiteTwice.mpr unit
  rw [Words.sizeTwice (Words.finiteTwice.mpr two),Words.sizeTwice two,Words.sizeTwice unit,Words.sizeUnit]

example (i : Nat) (h : i < Words.size (Twice (Twice (Twice Unit)))) :
    Words.component (Words.ofNat 5 : Byte) i = Words.testBit i 5 := Words.componentTabulate _ h

example : Words.testBit 0 5 ∧ ¬Words.testBit 1 5 ∧ Words.testBit 2 5 := by
  simp [Words.testBit,Words.bitRange,Words.mod2,Words.div2]

-- Apply HOL4's original op_type_sound to allocation, raised Subscript and raised Div.
private theorem opSoundAlloc :
    ∃ f s' r, storeTypeExtension fempty f ∧ StoreOK initialCtors s' f ∧
      doApp ([],machine.ffi) .aalloc [.lit (.int 1),.lit (.int 7)] = some ((s',machine.ffi),r) ∧
      r = .val (.loc True 0) ∧ Has 0 initialCtors f (.loc True 0) (Tarray Tint) := by
  have args : listRel (Has 0 initialCtors fempty) [.lit (.int 7),.lit (.int 1)] [Tint,Tint].reverse :=
    ⟨roll .int,roll .int,trivial⟩
  obtain ⟨f,s',ffi',r,ext,typed,run,hr⟩ :=
    op_type_sound Unit initialCtors fempty [.lit (.int 7),.lit (.int 1)] .aalloc [Tint,Tint]
      (Tarray Tint) [] machine.ffi
      ⟨initialGood,nofun,nofun,initialStore,⟨Tint,rfl,rfl⟩,by simp [Tarray,Tint,checkFree],args⟩
  have eval : doApp ([],machine.ffi) .aalloc [.lit (.int 1),.lit (.int 7)] =
      some (([.array [.lit (.int 7)]],machine.ffi),.val (.loc True 0)) := by
    simp [doApp,doTyped,alloc]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at run
  obtain ⟨pairEq,rEq⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans eval))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pairEq
  subst rEq
  exact ⟨f,_, _,ext,typed,eval,rfl,hr⟩

private theorem opSoundSubscript :
    ∃ f, storeTypeExtension fempty f ∧ Has 0 initialCtors f subscriptExn Texn := by
  have hv : Has 0 initialCtors fempty (.vector []) (Tvector Tint) :=
    roll (.vector ⟨by simp [Tint,checkFree],nofun⟩)
  have args : listRel (Has 0 initialCtors fempty) [.lit (.int (-1)),.vector []] [Tvector Tint,Tint].reverse :=
    ⟨roll .int,hv,trivial⟩
  obtain ⟨f,s',ffi',r,ext,_,run,hr⟩ :=
    op_type_sound Unit initialCtors fempty [.lit (.int (-1)),.vector []] .vsub [Tvector Tint,Tint]
      Tint [] machine.ffi
      ⟨initialGood,nofun,nofun,initialStore,rfl,by simp [Tint,checkFree],args⟩
  have eval : doApp ([],machine.ffi) .vsub [.vector [],.lit (.int (-1))] =
      some (([],machine.ffi),.err (.raise subscriptExn)) := by
    simp [doApp,doTyped]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at run
  obtain ⟨_,rEq⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans eval))
  subst rEq
  exact ⟨f,ext,hr⟩

private theorem opSoundDiv :
    ∃ f, storeTypeExtension fempty f ∧ Has 0 initialCtors f divExn Texn := by
  have args : listRel (Has 0 initialCtors fempty) [.lit (.int 0),.lit (.int 7)] [Tint,Tint].reverse :=
    ⟨roll .int,roll .int,trivial⟩
  obtain ⟨f,s',ffi',r,ext,_,run,hr⟩ :=
    op_type_sound Unit initialCtors fempty [.lit (.int 0),.lit (.int 7)] (.arith (.div .down) .int) [Tint,Tint]
      Tint [] machine.ffi
      ⟨initialGood,nofun,nofun,initialStore,by simp [typeOp,arity?,primType],by simp [Tint,checkFree],args⟩
  have eval : doApp ([],machine.ffi) (.arith (.div .down) .int) [.lit (.int 7),.lit (.int 0)] =
      some (([],machine.ffi),.err (.raise divExn)) := by
    simp [doApp,doTyped,doArith,intArith,checkPrim,theInt]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] at run
  obtain ⟨_,rEq⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans eval))
  subst rEq
  exact ⟨f,ext,hr⟩

private theorem ptrEqPreserved :
    ∃ m, Has 0 initialCtors m yes Tbool := by
  have typed : Typed openTypesEnv .empty (.app .ptrEq [one,one]) Tbool :=
    .app (.cons .lit (.cons .lit .nil)) ⟨Tint,rfl,rfl⟩ (by simp [Tbool,checkFree])
  have run : evaluate alternatingMachine openValues [.app .ptrEq [one,one]] =
      ({alternatingMachine with ptrEq := fun i j => if i = 0 then alternatingMachine.ptrEq 0 (j + 1) else alternatingMachine.ptrEq i j},
        .val [yes]) := by
    simp [one,alternatingMachine,machine,evaluate,sequence,evalApp,evalLit,dispatch,checkEq,litCompare]
    rfl
  obtain ⟨m,_,_,_,_,hv⟩ :=
    (exp_type_sound Unit initialCtors).1 alternatingMachine openValues [.app .ptrEq [one,one]] (.val [yes]) _
      openTypesEnv .empty [Tbool] 0 fempty
      ⟨run,openValid,trivial,initialGood,rfl,openMatched,initialStore,fun no => (no rfl).elim,.cons typed .nil⟩
  exact ⟨m,(show listRel (Has 0 initialCtors m) [yes] [Tbool] from hv).1⟩

open Lean in
run_cmd do
  for n in [``opSoundAlloc,``opSoundSubscript,``opSoundDiv,``ptrEqPreserved,``op_type_sound.holds,
      ``ops_op_distinct.holds,``ops_type_op.holds,``ops_do_app_misc.holds,``ops_do_app_vec.holds,
      ``ops_do_app_arr.holds,``ops_do_app_str.holds,``ops_do_app_w8.holds,
      ``ops_evaluate_ptreq.holds,``ops_evaluate_app.holds,``do_eq_def.holds,``copy_array_def.holds,
      ``prim_type_op.holds,``prim_do_app.holds,``prim_do_app_bytes.holds,``prim_evaluate_app.holds,
      ``do_arith_def.holds,``do_conversion_def.holds,``do_test_def.holds,``do_compare_def.holds,``call_FFI_def.holds] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [(``opSoundAlloc,``op_type_sound), (``opSoundSubscript,``op_type_sound), (``opSoundDiv,``op_type_sound),
      (``op_type_sound,``opSound), (``ptrEqPreserved,``exp_type_sound)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"

end Hol2Lean.CakeML.Ref.Tests
