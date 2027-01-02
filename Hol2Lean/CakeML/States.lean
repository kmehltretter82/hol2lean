import Hol2Lean.CakeML.Declarations

/- The state of a running program, its foreign calls and its results. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

inductive SharedOp where
  | read | write
  deriving Inhabited, DecidableEq

inductive Channel where
  | external (name : MLString)
  | shared (op : SharedOp)
  deriving Inhabited, DecidableEq

inductive Outcome where
  | failed | diverged
  deriving Inhabited

/-- A call that did not return. -/
structure FinalEvent where
  channel : Channel
  config : List Byte
  bytes : List Byte
  outcome : Outcome
  deriving Inhabited

/-- A call that returned, with each byte before and after it. -/
structure Event where
  channel : Channel
  config : List Byte
  bytes : List (Byte × Byte)
  deriving Inhabited

inductive Answer (α : Type u) where
  | back (data : α) (bytes : List Byte)
  | final (o : Outcome)

instance : Inhabited (Answer α) := ⟨.final .failed⟩

/-- The environment of a program. An oracle answers each foreign call. -/
structure Foreign (α : Type u) where
  oracle : Channel → α → List Byte → List Byte → Answer α
  data : α
  events : List Event

instance [Nonempty α] : Nonempty (Foreign α) :=
  Nonempty.elim (inferInstance : Nonempty α) fun a => ⟨⟨fun _ _ _ _ => .final .failed,a,[]⟩⟩

inductive Reply (α : Type u) where
  | back (ffi : Foreign α) (bytes : List Byte)
  | final (e : FinalEvent)

instance : Inhabited (Reply α) := ⟨.final default⟩

def answerCase (a : Answer α) (f : α → List Byte → β) (g : Outcome → β) :=
  match a with | .back x ws => f x ws | .final o => g o
def replyCase (r : Reply α) (f : Foreign α → List Byte → β) (g : FinalEvent → β) :=
  match r with | .back x ws => f x ws | .final e => g e

/-- A call with the empty name has no effect. A reply of the wrong length
    counts as a failed call. -/
def callForeign (t : Foreign α) (ch : Channel) (conf ws : List Byte) : Reply α :=
  if ch ≠ .external (Candle.lit "") then
    match t.oracle ch t.data conf ws with
    | .back x us =>
      if us.length = ws.length then
        .back {t with data := x, events := t.events ++ [⟨ch,conf,ws.zip us⟩]} us
      else .final ⟨ch,conf,ws,.failed⟩
    | .final o => .final ⟨ch,conf,ws,o⟩
  else .back t ws

inductive Abort where
  | typeError | timeout | ffi (event : FinalEvent)
  deriving Inhabited

inductive Err (V : Type u) where
  | raise (v : V)
  | abort (a : Abort)

instance : Inhabited (Err V) := ⟨.abort .typeError⟩

inductive Result (A : Type u) (V : Type v) where
  | val (x : A)
  | err (e : Err V)

instance : Inhabited (Result A V) := ⟨.err (.abort .typeError)⟩

def abortCase (e : Abort) (a b : α) (f : FinalEvent → α) :=
  match e with | .typeError => a | .timeout => b | .ffi ev => f ev

def errCase (e : Err V) (r : V → α) (a : Abort → α) :=
  match e with | .raise v => r v | .abort x => a x

def resultCase (r : Result A V) (f : A → α) (e : Err V → α) :=
  match r with | .val x => f x | .err x => e x

def listResult : Result A V → Result (List A) V
  | .val x => .val [x]
  | .err e => .err e

structure State (α : Type u) where
  refs : Memory Val
  ffi : Foreign α
  nextType : Nat
  nextExn : Nat
  clock : Nat
  ptrEq : Nat → Nat → Bool
  evalState : Option EvalState
  evalOracle : EvalOracle

/-- The state before any declaration has run, without `Eval`. -/
def State.start (ffi : Foreign α) (clock : Nat := 0) : State α where
  refs := []
  ffi
  nextType := 0
  nextExn := 0
  clock
  ptrEq := fun _ _ => true
  evalState := none
  evalOracle := fun _ => (none,fun _ _ _ => 0)

instance [Nonempty α] : Nonempty (State α) :=
  Nonempty.elim (inferInstance : Nonempty (Foreign α)) fun f => ⟨.start f⟩

def setRefs (f : Memory Val → Memory Val) (s : State α) := {s with refs := f s.refs}
def setFfi (f : Foreign α → Foreign β) (s : State α) : State β :=
  ⟨s.refs,f s.ffi,s.nextType,s.nextExn,s.clock,s.ptrEq,s.evalState,s.evalOracle⟩
def setVars (f : Names V → Names W) (e : SemEnv V) : SemEnv W := ⟨f e.v,e.c⟩

-- HOL4 orders the type arguments by first occurrence.
def failure {V A} (e : Err V) : Result A V := .err e

abbrev StoreIO (α : Type u) := Memory Val × Foreign α

end Hol2Lean.CakeML.Ref
