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
    sequence,evalOne,applyOp,doApp,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
    nsEmpty,nsBind,Lib.optionCase,resolve,search]

private theorem orderRun : evaluate machine values [orderTest] = result 1 := by
  simp [orderTest,values,result,refOne,one,seven,writeSeven,readRef,localRef,evaluate,
    sequence,evalOne,applyOp,doApp,alloc,writeRef,CakeML.lookup,machine,nsOptBind,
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
  evaluateSound initialGood.1 valid mono initialStore matched (.cons typedProgram (.cons typedOrder .nil))

run_cmd do
  for n in [``programRun,``orderRun,``consume,``withWeakening,``initialGood,``evaluateSound,
      ``ref_evaluate_sound.holds,``ref_op_sound.holds] do
    discard <| Statements.checkedAxioms n

-- A well-typed but different interpretation of type_e must fail agreement.
private def rejectsAll : Static := {staticModel with typeE := fun _ _ _ _ => False}

open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  let U ← ofExcept Source.checkedTable
  let slot (table : Statements.Table) := table.constants.findIdx? fun t =>
    Statements.nameOf t == "HOL4.typeSystem.type_e"
  let some i := slot T | throwError "missing expression typing"
  let some j := slot U | throwError "missing typing parameter"
  let saved ← get
  let err ← try
    Alignment.agree T i U j (some ``rejectsAll)
    pure ""
  catch e => e.toMessageData.toString
  set saved
  unless err.contains "type mismatch" do throwError "unexpected result for a changed type_e: {err}"

open Lean in
run_cmd do
  for (consumer,law) in [
      (``consume,``ref_evaluate_sound), (``ref_evaluate_sound,``evaluateSound),
      (``ref_op_sound,``primitive), (``primitive,``Source.Facts.store_assign_type_sound),
      (``primitive,``Source.Facts.store_alloc_type_sound), (``primitive,``Source.Facts.type_s_reference)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"

end Hol2Lean.CakeML.Ref.Tests
