import Hol2Lean.CakeML.InitialSound
import Hol2Lean.CakeML.ReferenceTable

/- HOL4's declarations, whole programs, initial state and operators without a
   type, next to their Lean counterparts. Everything else about expressions
   comes from `Ref.Article`. -/
namespace Hol2Lean.CakeML.Ref.Article.Programs
open Candle Candle.Faithful Store Environment

def progLibrary : Statements.Export where
  article := include_str "../../experiments/statements/progLibrary.art"
  names := include_str "../../experiments/statements/progLibrary.names"
  schemes := include_str "../../experiments/statements/progLibrary.tsv"

def progSyntax : Statements.Export where
  article := include_str "../../experiments/statements/progSyntax.art"
  names := include_str "../../experiments/statements/progSyntax.names"
  schemes := include_str "../../experiments/statements/progSyntax.tsv"

def progStates : Statements.Export where
  article := include_str "../../experiments/statements/progStates.art"
  names := include_str "../../experiments/statements/progStates.names"
  schemes := include_str "../../experiments/statements/progStates.tsv"

def progTyping : Statements.Export where
  article := include_str "../../experiments/statements/progTyping.art"
  names := include_str "../../experiments/statements/progTyping.names"
  schemes := include_str "../../experiments/statements/progTyping.tsv"

def progRuntime : Statements.Export where
  article := include_str "../../experiments/statements/progRuntime.art"
  names := include_str "../../experiments/statements/progRuntime.names"
  schemes := include_str "../../experiments/statements/progRuntime.tsv"

def progEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/progEvaluation.art"
  names := include_str "../../experiments/statements/progEvaluation.names"
  schemes := include_str "../../experiments/statements/progEvaluation.tsv"

def progInvariants : Statements.Export where
  article := include_str "../../experiments/statements/progInvariants.art"
  names := include_str "../../experiments/statements/progInvariants.names"
  schemes := include_str "../../experiments/statements/progInvariants.tsv"

def progDeclarations : Statements.Export where
  article := include_str "../../experiments/statements/progDeclarations.art"
  names := include_str "../../experiments/statements/progDeclarations.names"
  schemes := include_str "../../experiments/statements/progDeclarations.tsv"

def progBehaviour : Statements.Export where
  article := include_str "../../experiments/statements/progBehaviour.art"
  names := include_str "../../experiments/statements/progBehaviour.names"
  schemes := include_str "../../experiments/statements/progBehaviour.tsv"

def progSemantics : Statements.Export where
  article := include_str "../../experiments/statements/progSemantics.art"
  names := include_str "../../experiments/statements/progSemantics.names"
  schemes := include_str "../../experiments/statements/progSemantics.tsv"

def progSoundness : Statements.Export where
  article := include_str "../../experiments/statements/progSoundness.art"
  names := include_str "../../experiments/statements/progSoundness.names"
  schemes := include_str "../../experiments/statements/progSoundness.tsv"

def progInitial : Statements.Export where
  article := include_str "../../experiments/statements/progInitial.art"
  names := include_str "../../experiments/statements/progInitial.names"
  schemes := include_str "../../experiments/statements/progInitial.tsv"

def fullOperators : Statements.Export where
  article := include_str "../../experiments/statements/fullOperators.art"
  names := include_str "../../experiments/statements/fullOperators.names"
  schemes := include_str "../../experiments/statements/fullOperators.tsv"

def fullTyping : Statements.Export where
  article := include_str "../../experiments/statements/fullTyping.art"
  names := include_str "../../experiments/statements/fullTyping.names"
  schemes := include_str "../../experiments/statements/fullTyping.tsv"

def fullRuntime : Statements.Export where
  article := include_str "../../experiments/statements/fullRuntime.art"
  names := include_str "../../experiments/statements/fullRuntime.names"
  schemes := include_str "../../experiments/statements/fullRuntime.tsv"

def fullEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/fullEvaluation.art"
  names := include_str "../../experiments/statements/fullEvaluation.names"
  schemes := include_str "../../experiments/statements/fullEvaluation.tsv"

def existsUnique (p : A → Prop) : Prop := (∃ x, p x) ∧ ∀ x y, p x ∧ p y → x = y
def inter (s t : A → Prop) (x : A) : Prop := s x ∧ t x
def diff (s t : A → Prop) (x : A) : Prop := s x ∧ ¬t x
def subset (s t : A → Prop) : Prop := ∀ x, s x → t x
def optionAll (p : A → Prop) : Option A → Prop | none => True | some x => p x

def decCase (d : Dec) (letD : Locs → Pat → Expr → A) (letrecD : Locs → Funs Expr → A)
    (typeD : Locs → List TypeDef → A) (abbrevD : Locs → List MLString → MLString → AstTy → A)
    (exnD : Locs → MLString → List AstTy → A) (modD : MLString → List Dec → A) (localD : List Dec → List Dec → A)
    (envD : MLString → A) (openD : Locs → List MLString → A) : A :=
  match d with
  | .letD l p e => letD l p e
  | .letrecD l fs => letrecD l fs
  | .typeD l ts => typeD l ts
  | .abbrevD l xs k t => abbrevD l xs k t
  | .exnD l k ts => exnD l k ts
  | .modD m ds => modD m ds
  | .localD a b => localD a b
  | .envD x => envD x
  | .openD l path => openD l path

def endingCase (e : Ending) (success memoryOut : A) (foreign : FinalEvent → A) : A :=
  match e with | .success => success | .memoryOut => memoryOut | .foreign x => foreign x
def behaviourCase (b : Behaviour) (diverge : LazyList Event → A) (terminate : Ending → List Event → A) (fail : A) : A :=
  match b with | .diverge t => diverge t | .terminate e t => terminate e t | .fail => fail

def thunkOpCase (o : ThunkOp) (alloc update : ThunkMode → A) (force : A) : A :=
  match o with | .alloc m => alloc m | .update m => update m | .force => force
def thunkViewCase (r : ThunkView) (badRef notThunk : A) (thunk : ThunkMode → Val → A) : A :=
  match r with | .badRef => badRef | .notThunk => notThunk | .thunk m v => thunk m v

def opCase (o : Op) (arith : Arith → Prim → A) (unsafeIndexArith : Arith → A) (unsafeIndexTest : Test → A)
    (convert : Prim → Prim → A) (equality polyCompare ptrEq : A) (test : Test → Prim → A)
    (call write alloc read aw8alloc aw8sub aw8length aw8ScanEq aw8ScanNeq aw8update aw8subBit aw8updateBit
      copyStrStr copyStrAw8 copyAw8Str copyAw8Aw8 copyVecVec copyVecArr copyArrVec copyArrArr xorAw8StrUnsafe
      implode explode strsub strlen strScanEq strScanNeq strcat vfromList vsub vlength
      aalloc aallocEmpty aallocFixed asub alength aupdate strsubUnsafe vsubUnsafe asubUnsafe aupdateUnsafe
      aw8subUnsafe aw8updateUnsafe aw8subBitUnsafe aw8updateBitUnsafe : A) (thunk : ThunkOp → A)
    (listAppend configGC : A) (ffi : MLString → A) (eval envId : A) : A :=
  match o with
  | .arith a p => arith a p | .unsafeIndexArith a => unsafeIndexArith a | .unsafeIndexTest t => unsafeIndexTest t
  | .convert p q => convert p q | .equality => equality | .polyCompare => polyCompare | .ptrEq => ptrEq
  | .test t p => test t p | .call => call | .write => write | .alloc => alloc | .read => read
  | .aw8alloc => aw8alloc | .aw8sub => aw8sub | .aw8length => aw8length | .aw8ScanEq => aw8ScanEq
  | .aw8ScanNeq => aw8ScanNeq | .aw8update => aw8update | .aw8subBit => aw8subBit | .aw8updateBit => aw8updateBit
  | .copyStrStr => copyStrStr | .copyStrAw8 => copyStrAw8 | .copyAw8Str => copyAw8Str | .copyAw8Aw8 => copyAw8Aw8
  | .copyVecVec => copyVecVec | .copyVecArr => copyVecArr | .copyArrVec => copyArrVec | .copyArrArr => copyArrArr
  | .xorAw8StrUnsafe => xorAw8StrUnsafe | .implode => implode | .explode => explode | .strsub => strsub
  | .strlen => strlen | .strScanEq => strScanEq | .strScanNeq => strScanNeq | .strcat => strcat
  | .vfromList => vfromList | .vsub => vsub | .vlength => vlength | .aalloc => aalloc | .aallocEmpty => aallocEmpty
  | .aallocFixed => aallocFixed | .asub => asub | .alength => alength | .aupdate => aupdate
  | .strsubUnsafe => strsubUnsafe | .vsubUnsafe => vsubUnsafe | .asubUnsafe => asubUnsafe
  | .aupdateUnsafe => aupdateUnsafe | .aw8subUnsafe => aw8subUnsafe | .aw8updateUnsafe => aw8updateUnsafe
  | .aw8subBitUnsafe => aw8subBitUnsafe | .aw8updateBitUnsafe => aw8updateBitUnsafe | .thunk t => thunk t
  | .listAppend => listAppend | .configGC => configGC | .ffi x => ffi x | .eval => eval | .envId => envId

/- The evaluator stores truth values as Booleans, HOL4's statements use
   propositions. These functions translate between them. -/
abbrev EvalChoice := Prop × List EvalCall × EvalCall →
  Option MLString × (Val → Memory Val → (Nat → Nat → Prop) → Nat)

noncomputable def toChoice (f : EvalOracle) : EvalChoice := fun p =>
  let r := f (@decide p.1 (Classical.propDecidable _),p.2)
  (r.1,fun v m q => r.2 v m fun i j => @decide (q i j) (Classical.propDecidable _))
def ofChoice (f : EvalChoice) : EvalOracle := fun p =>
  let r := f (p.1 = true,p.2)
  (r.1,fun v m q => r.2 v m fun i j => q i j = true)

def setOracle (f : (Channel → α → List Byte → List Byte → Answer α) → Channel → α → List Byte → List Byte → Answer α)
    (t : Foreign α) := {t with oracle := f t.oracle}

def setNextType (f : Nat → Nat) (s : State α) := {s with nextType := f s.nextType}
def setNextExn (f : Nat → Nat) (s : State α) := {s with nextExn := f s.nextExn}
def setEvalState (f : Option EvalState → Option EvalState) (s : State α) := {s with evalState := f s.evalState}
noncomputable def getEvalOracle (s : State α) : EvalChoice := toChoice s.evalOracle
noncomputable def setEvalOracle (f : EvalChoice → EvalChoice) (s : State α) : State α :=
  {s with evalOracle := ofChoice (f (getEvalOracle s))}

def setDecode (f : (Val → Option (List Dec)) → (Val → Option (List Dec))) (s : EvalState) := {s with decode := f s.decode}
def setCounter (f : Nat × Nat × Nat → Nat × Nat × Nat) (s : EvalState) := {s with counter := f s.counter}
def getInitOK (s : EvalState) (a b : Val) : Prop := s.initOK a b = true
noncomputable def setInitOK (f : (Val → Val → Prop) → (Val → Val → Prop)) (s : EvalState) :=
  {s with initOK := fun a b => @decide (f (getInitOK s) a b) (Classical.propDecidable _)}
def getInitialised (s : EvalState) : Prop := s.initialised = true
noncomputable def setInitialised (f : Prop → Prop) (s : EvalState) :=
  {s with initialised := @decide (f (getInitialised s)) (Classical.propDecidable _)}
def setClosure (f : Val → Val) (s : EvalState) := {s with closure := f s.closure}
def setHistory (f : List EvalCall → List EvalCall) (s : EvalState) := {s with history := f s.history}

def distinctCtors (t : TypeDef) : Prop := (t.2.2.map Prod.fst).Nodup
def combine (env : Env) (r : Result Env A) : Result Env A :=
  match r with | .val inner => .val (extendEnv inner env) | .err e => .err e

def dataValue (v : Val) : Prop := isData v = true
def dataValues (vs : List Val) : Prop := areData vs = true
def testIndex (s : Memory A) (o : Test) (vs : List Val) : Option Prop := (indexTest s o vs).map (· = true)

def articles := [("progLibrary",progLibrary), ("progSyntax",progSyntax), ("progStates",progStates),
  ("progTyping",progTyping), ("progRuntime",progRuntime), ("progEvaluation",progEvaluation),
  ("progInvariants",progInvariants), ("progDeclarations",progDeclarations), ("progBehaviour",progBehaviour),
  ("progSemantics",progSemantics), ("progSoundness",progSoundness), ("progInitial",progInitial),
  ("fullOperators",fullOperators), ("fullTyping",fullTyping), ("fullRuntime",fullRuntime),
  ("fullEvaluation",fullEvaluation)]

def operators := Article.operators ++ [
  ("HOL4.ast.thunk_op",0,"ThunkOp"), ("HOL4.semanticPrimitives.dest_thunk_ret",0,"ThunkView"),
  ("HOL4.ast.dec",0,"Dec"), ("HOL4.semanticPrimitives.source_eval_state",0,"EvalState"),
  ("HOL4.llist.llist",1,"LazyList"), ("HOL4.ffi.outcome",0,"Ending"), ("HOL4.ffi.behaviour",0,"Behaviour")]

def vocabulary := Article.vocabulary ++
  fromTheory "ast" [("Dlet","Dec.letD"), ("Dletrec","Dec.letrecD"), ("Dtype","Dec.typeD"), ("Dtabbrev","Dec.abbrevD"),
    ("Dexn","Dec.exnD"), ("Dmod","Dec.modD"), ("Dlocal","Dec.localD"), ("Denv","Dec.envD"), ("Dopen","Dec.openD"),
    ("dec_CASE","decCase"), ("AllocThunk","ThunkOp.alloc"), ("UpdateThunk","ThunkOp.update"),
    ("ForceThunk","ThunkOp.force"), ("thunk_op_CASE","thunkOpCase"), ("op_CASE","opCase"),
    ("Strsub_unsafe","Op.strsubUnsafe"), ("Vsub_unsafe","Op.vsubUnsafe"), ("Asub_unsafe","Op.asubUnsafe"),
    ("Aupdate_unsafe","Op.aupdateUnsafe"), ("Aw8sub_unsafe","Op.aw8subUnsafe"), ("Aw8update_unsafe","Op.aw8updateUnsafe"),
    ("Aw8subBit_unsafe","Op.aw8subBitUnsafe"), ("Aw8updateBit_unsafe","Op.aw8updateBitUnsafe"),
    ("XorAw8Str_unsafe","Op.xorAw8StrUnsafe"), ("AallocFixed","Op.aallocFixed"),
    ("UnsafeIndexArith","Op.unsafeIndexArith"), ("UnsafeIndexTest","Op.unsafeIndexTest"),
    ("ThunkOp","Op.thunk"), ("Eval","Op.eval"), ("Env_id","Op.envId")] ++
  fromTheory "pred_set" [("INTER","inter"), ("DIFF","diff"), ("SUBSET","subset"), ("DISJOINT","disjoint")] ++
  fromTheory "option" [("OPTION_ALL","optionAll")] ++
  fromTheory "list" [("MAP2","List.zipWith"), ("isPREFIX","List.IsPrefix")] ++
  [("HOL4.bool.?!","existsUnique"), ("HOL4.indexedLists.MAPi","List.mapIdx"), ("HOL4.finite_map.o_f","mapRange"),
    ("HOL4.lprefix_lub.lprefix_lub","LazyList.lub"), ("HOL4.evaluate.evaluate_decs","evaluateDecs"),
    ("HOL4.evaluate.skip_ptr_eq","skipAnswers Prop"), ("HOL4.evaluate.do_eval_res","callEval")] ++
  fromTheory "llist" [("LNIL","LazyList.nil"), ("LCONS","LazyList.cons"), ("LTAKE","LazyList.take"),
    ("fromList","LazyList.ofList"), ("toList","LazyList.toList"), ("LPREFIX","LazyList.before")] ++
  fromTheory "ffi" [("Success","Ending.success"), ("Resource_limit_hit","Ending.memoryOut"),
    ("FFI_outcome","Ending.foreign"), ("outcome_CASE","endingCase"), ("Diverge","Behaviour.diverge"),
    ("Terminate","Behaviour.terminate"), ("Fail","Behaviour.fail"), ("behaviour_CASE","behaviourCase"),
    ("recordtype\\.ffi_state\\.seldef\\.oracle_fupd","setOracle")] ++
  fromTheory "semanticPrimitives" ([("build_constrs","buildCtors"), ("build_tdefs","buildTypes"),
    ("check_dup_ctors","distinctCtors"), ("check_exp_constructors","checkCtors"), ("combine_dec_result","combine"),
    ("declare_env","declareEnv"), ("BadRef","ThunkView.badRef"), ("NotThunk","ThunkView.notThunk"),
    ("IsThunk","ThunkView.thunk"), ("dest_thunk_ret_CASE","thunkViewCase"), ("dest_thunk","destThunk"),
    ("update_thunk","updateThunk"), ("bad_thunk_update","badUpdate"), ("thunk_op","thunkOp"), ("xor_bytes","xorBytes"),
    ("index_in_bounds","inBounds"), ("index_witness_length","witnessLimit"), ("unsafe_index_bound","indexLimit"),
    ("do_unsafe_index_arith","indexArith"), ("do_unsafe_index_test","testIndex"), ("nat_to_v","numV"),
    ("data_v","dataValue"), ("data_v_list","dataValues"), ("eval_error_msg","evalMessage"), ("do_eval","decodeCall"),
    ("do_eval_init","evalInit"), ("reset_env_generation","resumeGeneration")] ++
    [("eval_state","State.evalState"), ("eval_state_fupd","setEvalState"), ("eval_oracle","getEvalOracle"),
      ("eval_oracle_fupd","setEvalOracle"), ("next_type_stamp_fupd","setNextType"),
      ("next_exn_stamp_fupd","setNextExn")].map (fun (f,v) => ("recordtype\\.state\\.seldef\\." ++ f,v)) ++
    [("decode_decs","EvalState.decode"), ("decode_decs_fupd","setDecode"), ("env_id_counter","EvalState.counter"),
      ("env_id_counter_fupd","setCounter"), ("init_ok","getInitOK"), ("init_ok_fupd","setInitOK"),
      ("initialised","getInitialised"), ("initialised_fupd","setInitialised"), ("closure","EvalState.closure"),
      ("closure_fupd","setClosure"), ("history","EvalState.history"), ("history_fupd","setHistory")].map fun (f,v) =>
        ("recordtype\\.source_eval_state\\.seldef\\." ++ f,v)) ++
  fromTheory "typeSystem" [("tscheme_inst","schemeInst"), ("tenv_add_tvs","addTvs"), ("type_pe_determ","determined"),
    ("check_ctor_tenv","checkTypes"), ("build_ctor_tenv","ctorTypes"), ("tenvLift","liftTypes"),
    ("type_d","TypedDec"), ("type_ds","TypedDecs")] ++
  fromTheory "typeSoundInvariants" [("datatype_signature","signature (List MLString) (List Ty) Nat"),
    ("preserves_datatype_signatures","keepsTypes Nat (List MLString) (List Ty)"), ("consistent_ctMap","consistent"),
    ("type_sound_invariant","Invariant")] ++
  fromTheory "semantics" [("evaluate_prog_with_clock","runProgram"), ("semantics_determ","behaves"),
    ("semantics_prog","programBehaves")] ++
  fromTheory "primTypes" [("prim_types_program","initialDecs"), ("add_to_sem_env","addDecs"),
    ("prim_sem_env","initialState"), ("prim_tenv","initialTypes"), ("prim_type_ids","initialIds")]

def symbols := Statements.symbols (articles.map Prod.snd) operators vocabulary
def checkedTable := Programs.symbols.table `Hol2Lean.CakeML.Ref.Article.Programs.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Programs.symbols
end Table

end Hol2Lean.CakeML.Ref.Article.Programs
