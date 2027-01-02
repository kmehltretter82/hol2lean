import Hol2Lean.CakeML.States

/- Helpers for the operators without a type: thunks, integer operations
   within a bound, and `Eval`, which runs declarations that the program has
   computed. No well-typed program uses them, but HOL4's definitions of the
   operators and of evaluation cover them. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString lit)

/-- What the operands of a thunk operation refer to. -/
inductive ThunkView where
  | badRef
  | notThunk
  | thunk (m : ThunkMode) (v : Val)
  deriving Inhabited

instance (r : ThunkView) : Decidable (r = .notThunk) :=
  match r with
  | .notThunk => isTrue rfl
  | .badRef => isFalse nofun
  | .thunk .. => isFalse nofun

/-- A thunk lives at a location that equality must not compare. -/
def destThunk : List Val → Memory Val → ThunkView
  | [.loc equality k], s =>
    match CakeML.lookup k s with
    | none => .badRef
    | some (.thunk m v) => if checkProp equality then .badRef else .thunk m v
    | some _ => .notThunk
  | _, _ => .notThunk

/-- An evaluated thunk must not hold another thunk. -/
def badUpdate (m : ThunkMode) (v : Val) (s : Memory Val) : Prop :=
  m = .evaluated ∧ destThunk [v] s ≠ .notThunk

instance (m v s) : Decidable (badUpdate m v s) := inferInstanceAs (Decidable (_ ∧ _))

/-- Keep the value of a thunk that has just been forced. -/
def updateThunk : List Val → Memory Val → List Val → Option (Memory Val)
  | [.loc equality k], s, [v] =>
    if checkProp equality ∨ destThunk [v] s ≠ .notThunk then none else writeThunk k .evaluated v s
  | _, _, _ => none

/-- Create or overwrite a thunk. Forcing needs the evaluator. -/
def thunkOp (s : StoreIO α) : ThunkOp → List Val → Option (StoreIO α × Result Val V)
  | .alloc m, [v] =>
    if badUpdate m v s.1 then none
    else
      let (store,k) := alloc (.thunk m v) s.1
      some ((store,s.2),.val (.loc False k))
  | .update m, [.loc equality k,v] =>
    if checkProp equality ∨ badUpdate m v s.1 then none
    else (writeThunk k m v s.1).map fun store => ((store,s.2),.val (.con none []))
  | _, _ => none

/-- Combine the second list with the first, which must not be longer. -/
def xorBytes : List Byte → List Byte → Option (List Byte)
  | [], ws => some ws
  | _::_, [] => none
  | v::vs, w::ws => (xorBytes vs ws).map (Words.differ v w :: ·)

/-- Without a limit, an integer must be small on a 32-bit machine. -/
def inBounds : Option Nat → Int → Prop
  | none, i => -2 ^ 30 ≤ i ∧ i < 2 ^ 30
  | some limit, i => -Int.ofNat limit ≤ i ∧ i ≤ Int.ofNat limit

instance (b i) : Decidable (inBounds b i) := by cases b <;> (unfold inBounds; infer_instance)

/-- The size of a collection limits the integers used to index it. -/
def witnessLimit (s : Memory A) : Val → Option Nat
  | .vector vs => some (256 * vs.length)
  | .lit (.str str) => some (32 * strlen str)
  | .loc _ k =>
    match CakeML.lookup k s with
    | some (.array vs) => some (256 * vs.length)
    | some (.bytes ws) => some (32 * ws.length)
    | _ => none
  | _ => none

/-- The limit from an optional further operand. -/
def indexLimit (s : Memory A) : List Val → Option (Option Nat)
  | [] => some none
  | [v] => (witnessLimit s v).map some
  | _ => none

/-- Integer arithmetic whose operands and result must stay within bounds.
    The left summand is a raised exception. -/
def indexArith (s : Memory A) (o : Arith) : List Val → Option (Val ⊕ Val)
  | .lit (.int a) :: .lit (.int b) :: rest =>
    (indexLimit s rest).bind fun limit =>
      if inBounds limit a ∧ inBounds limit b then
        match intArith o a b with
        | none => none
        | some none => some (.inl divExn)
        | some (some i) => if inBounds limit i then some (.inr (.lit (.int i))) else none
      else none
  | _ => none

def indexTest (s : Memory A) (o : Test) : List Val → Option Bool
  | .lit (.int a) :: .lit (.int b) :: rest =>
    (indexLimit s rest).bind fun limit =>
      if inBounds limit a ∧ inBounds limit b then checkTest o .int (.lit (.int a) : Val) (.lit (.int b)) else none
  | _ => none

def numV (n : Nat) : Val := .lit (.int (Int.ofNat n))

mutual
/-- Whether a value is free of functions, locations and environments. -/
def isData : Val → Bool
  | .lit _ => true
  | .con _ vs | .vector vs => areData vs
  | _ => false

def areData : List Val → Bool
  | [] => true
  | v::vs => isData v && areData vs
end

/-- Use up `k` answers about pointer equality in the current epoch. -/
def skipAnswers (k : Nat) (answers : Nat → Nat → A) : Nat → Nat → A :=
  fun i j => if i = 0 then answers 0 (j + k) else answers i j

/-- A call with one operand initialises `Eval`. This succeeds only once. -/
def evalInit : List Val → Option EvalState → Option EvalState
  | [.con none [v,f]], some s =>
    if !s.initialised && s.initOK v f then some {s with initialised := true, closure := f} else none
  | _, _ => none

/-- Decode a call with an environment and declarations. It starts a new
    generation of environment numbers. -/
def decodeCall : List Val → Option EvalState → Option (Env × List Dec × Option EvalState)
  | [.env env id,code], some s =>
    match s.decode code, s.counter with
    | some ds, (_,_,next) =>
      if isData code then
        some (env,ds,some {s with counter := (next,0,next + 1), history := s.history ++ [(id,code)]})
      else none
    | none, _ => none
  | _, _ => none

/-- Return to an earlier generation of environment numbers. -/
def resumeGeneration : Option EvalState → Option EvalState → Option EvalState
  | some old, some s => some {s with counter := (old.counter.1,old.counter.2.1,s.counter.2.2)}
  | _, s => s

/-- The message of a failed call. The empty message means success. -/
def evalMessage (msg : MLString) : MLString := if msg = lit "" then lit "Compiler error" else msg

/-- Ask the oracle about a call. It fails with a message, or returns the
    declarations to run and starts a new epoch of pointer equality. -/
def callEval (vs : List Val) (s : State α) : State α × Result (Val ⊕ Env × List Dec) Val :=
  match decodeCall vs s.evalState, s.evalState, vs with
  | some (env,ds,es), some old, [.env outer id,code] =>
    match s.evalOracle (old.initialised,old.history,(id,code)) with
    | (none,_) => ({s with evalState := es, ptrEq := shiftSeq 1 s.ptrEq},.val (.inr (env,ds)))
    | (some msg,skip) =>
      ({s with ptrEq := skipAnswers (skip old.closure s.refs s.ptrEq) s.ptrEq},
        .val (.inl (.con none [.env outer id,.lit (.str (evalMessage msg))])))
  | _, _, _ => (s,.err (.abort .typeError))

end Hol2Lean.CakeML.Ref
