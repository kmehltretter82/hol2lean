import Hol2Lean.CakeML.References
import Hol2Lean.CakeML.InitialConstructors

namespace Hol2Lean.CakeML.Ref.Tests
open Candle Candle.Faithful Store Article.Facts

example : Meaning.Holds Article.Table.table ref_evaluate_sound.source := ref_evaluate_sound.holds
example : Meaning.Holds Article.Table.table ref_op_sound.source := ref_op_sound.holds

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
  ⟨[],⟨fun _ _ _ _ => .inr .failed,(),[]⟩,13,9,0⟩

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
    sequence,evalOne,layer,dispatch,applyOp,doApp,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
    nsEmpty,nsBind,Lib.optionCase,resolve,search]

private theorem orderRun : evaluate machine values [orderTest] = result 1 := by
  simp [orderTest,values,result,refOne,one,seven,writeSeven,readRef,localRef,evaluate,
    sequence,evalOne,layer,dispatch,applyOp,doApp,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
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
  callFreeSound initialGood.1 valid initialStore matched (.cons typedProgram (.cons typedOrder .nil))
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

private theorem localUse {d : Context} {t : Ty} {name : MLString}
    (entry : lookupVar (.short name) d types = some (0,t)) : Typed types d (useName name) t :=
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
    evaluate,sequence,evalApp,evalVar,evalLit,dispatch,applyOp,doOpApp,decClock,doApp,alloc,
    nsEmpty,nsBind,resolve,search,x,f,Candle.lit]

private theorem timeoutRun : evaluate machine values [effect] =
    (polyResult.1,.err (.abort .timeout)) := by
  simp [polyResult,values,machine,call,one,refOne,effect,
    evaluate,sequence,evalOne,layer,dispatch,applyOp,doOpApp,doApp,alloc,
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
  soundAt initialGood.1 budget (d := .empty) ⟨valid,trivial,rfl⟩ typedLoop (ticks budget) fempty values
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

end Hol2Lean.CakeML.Ref.Tests
