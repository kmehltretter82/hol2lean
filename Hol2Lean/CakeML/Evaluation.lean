import Hol2Lean.CakeML.Runtime

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

abbrev Val := Value Expr
abbrev Env := SemEnv Val

-- The reference operations carry the foreign state through unchanged.
inductive Channel where
  | external (name : MLString)
  | sharedRead | sharedWrite
  deriving Inhabited

inductive Outcome where
  | failed | diverged
  deriving Inhabited

abbrev FinalEvent := Channel × List Byte × List Byte × Outcome
abbrev Event := Channel × List Byte × List (Byte × Byte)

structure Foreign (α : Type u) where
  oracle : Channel → α → List Byte → List Byte → Sum (α × List Byte) Outcome
  data : α
  events : List Event

instance [Nonempty α] : Nonempty (Foreign α) :=
  Nonempty.elim (inferInstance : Nonempty α) fun a => ⟨⟨fun _ _ _ _ => .inr .failed,a,[]⟩⟩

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

/-- Only fields observed by these evaluation clauses. No operation here
    uses the dynamic evaluation state or the pointer equality oracles. -/
structure State (α : Type u) where
  refs : Memory Val
  ffi : Foreign α
  nextType : Nat
  nextExn : Nat
  clock : Nat

instance [Nonempty α] : Nonempty (State α) :=
  Nonempty.elim (inferInstance : Nonempty (Foreign α)) fun f => ⟨⟨[],f,0,0,0⟩⟩

def setRefs (f : Memory Val → Memory Val) (s : State α) := {s with refs := f s.refs}
def setFfi (f : Foreign α → Foreign β) (s : State α) : State β :=
  ⟨s.refs,f s.ffi,s.nextType,s.nextExn,s.clock⟩
def setVars (f : Names V → Names W) (e : SemEnv V) : SemEnv W := ⟨f e.v,e.c⟩

-- HOL4 orders the type arguments by first occurrence.
def failure {V A} (e : Err V) : Result A V := .err e

abbrev StoreIO (α : Type u) := Memory Val × Foreign α

def doApp (s : StoreIO α) : Op → List Val → Option (StoreIO α × Result Val Val)
  | .alloc, [v] =>
    let (store,k) := alloc (.ref v) s.1
    some ((store,s.2), .val (.loc True k))
  | .read, [.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.ref v) => some (s,.val v)
    | _ => none
  | .write, [.loc _ k,v] =>
    match writeRef k v s.1 with
    | some store => some ((store,s.2), .val (.con none []))
    | none => none
  | _, _ => none

abbrev Runner (α : Type u) (A : Type) := State α → Env → State α × Result A Val

def sequence : List (Runner α Val) → Runner α (List Val)
  | [], s, _ => (s,.val [])
  | head :: tail, s, env =>
    match head s env with
    | (s',.err e) => (s',.err e)
    | (s',.val v) =>
      match sequence tail s' env with
      | (s'',.err e) => (s'',.err e)
      | (s'',.val vs) => (s'',.val (v::vs))

def applyOp (op : Op) (s : State α) (vs : List Val) : State α × Result Val Val :=
  match doApp (s.refs,s.ffi) op vs.reverse with
  | none => (s,.err (.abort .typeError))
  | some ((refs,ffi),r) => ({s with refs,ffi},r)

def evalOne : Expr → Runner α Val
  | .lit l => fun s _ => (s,.val (.lit l))
  | .var x => fun s env =>
    match resolve env.v x with
    | none => (s,.err (.abort .typeError))
    | some v => (s,.val v)
  | .fn x body => fun s env => (s,.val (.closure env x body))
  | .letE x bound body => fun s env =>
    match evalOne bound s env with
    | (s',.err e) => (s',.err e)
    | (s',.val v) => evalOne body s' {env with v := nsOptBind x v env.v}
  | .app op args => fun s env =>
    match sequence (args.map evalOne).reverse s env with
    | (s',.err e) => (s',.err e)
    | (s',.val vs) => applyOp op s' vs

def evaluate (s : State α) (env : Env) (es : List Expr) :=
  sequence (es.map evalOne) s env

end Hol2Lean.CakeML.Ref
