import Hol2Lean.CakeML.Matching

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

def buildRecEnv (fs : Funs Expr) (env : Env) (base : Names Val) :=
  fs.foldr (fun p tail => nsBind p.1 (.recclosure env fs p.1) tail) base

def doOpApp : List Val → Option (Env × Expr)
  | [.closure env x e,v] => some ({env with v := nsBind x v env.v},e)
  | [.recclosure env fs f,v] =>
    if (fs.map Prod.fst).Nodup then
      (search f fs).map fun (x,e) =>
        ({env with v := nsBind x v (buildRecEnv fs env env.v)},e)
    else none
  | _ => none

def decClock (s : State α) := {s with clock := s.clock - 1}

abbrev Recur (α : Type u) := Expr → Runner α Val

def dispatch (recur : Recur α) (op : Op) (s : State α) (vs : List Val) :=
  if op = .call then
    match doOpApp vs.reverse with
    | none => (s,.err (.abort .typeError))
    | some (env,e) =>
      if s.clock = 0 then (s,.err (.abort .timeout))
      else recur e (decClock s) env
  else applyOp op s vs

def andThen (out : State α × Result A Val) (next : State α → A → State α × Result B Val) :
    State α × Result B Val :=
  match out with
  | (s,.err e) => (s,.err e)
  | (s,.val v) => next s v

def raiseOr (out : State α × Result A Val) (next : State α → Val → State α × Result A Val) :
    State α × Result A Val :=
  match out with
  | (s,.err (.raise v)) => next s v
  | (s,.err (.abort a)) => (s,.err (.abort a))
  | (s,.val v) => (s,.val v)

/-- The exception raised when no row of a match applies. -/
def bindExn : Val := .con (some (.exnStamp 0)) []

def extend (b : Binds Val) (env : Env) : Env := {env with v := nsAppend (fromList b) env.v}

def extendEnv (inner env : Env) : Env := ⟨nsAppend inner.v env.v,nsAppend inner.c env.c⟩

def openEnv (path : List MLString) (env : Env) : Option Env :=
  (openModule path env.v).bind fun v => (openModule path env.c).map fun c => ⟨v,c⟩

mutual
/-- Structural recursion evaluates arguments, lets, rows and sequences.
    Only entry to a function body needs recursion on the clock. -/
def layer (recur : Recur α) : Recur α
  | .lit l => fun s _ => (s,.val (.lit l))
  | .var x => fun s env =>
    match resolve env.v x with
    | none => (s,.err (.abort .typeError))
    | some v => (s,.val v)
  | .fn x body => fun s env => (s,.val (.closure env x body))
  | .raise e => fun s env => andThen (layer recur e s env) fun t v => (t,.err (.raise v))
  | .con k es => fun s env =>
    if conCheck env.c k es.length then
      andThen (sequence (es.map (layer recur)).reverse s env) fun t vs =>
        match buildConv env.c k vs.reverse with
        | none => (t,.err (.abort .typeError))
        | some v => (t,.val v)
    else (s,.err (.abort .typeError))
  | .log op a b => fun s env => andThen (layer recur a s env) fun t v =>
    match asBool v with
    | none => (t,.err (.abort .typeError))
    | some x => if op.more x then layer recur b t env else (t,.val v)
  | .ifE a b c => fun s env => andThen (layer recur a s env) fun t v =>
    match asBool v with
    | none => (t,.err (.abort .typeError))
    | some x => if x then layer recur b t env else layer recur c t env
  | .letE x bound body => fun s env =>
    match (layer recur) bound s env with
    | (s',.err e) => (s',.err e)
    | (s',.val v) => (layer recur) body s' {env with v := nsOptBind x v env.v}
  | .letrec fs body => fun s env =>
    if (fs.map Prod.fst).Nodup then
      layer recur body s {env with v := buildRecEnv fs env env.v}
    else (s,.err (.abort .typeError))
  | .app op args => fun s env =>
    match sequence (args.map (layer recur)).reverse s env with
    | (s',.err e) => (s',.err e)
    | (s',.val vs) => dispatch recur op s' vs
  | .mat e rows => fun s env => andThen (layer recur e s env) fun t v =>
    if canMatch env.c t.refs (rows.map Prod.fst) v then
      layerRows recur rows v bindExn t env
    else (t,.err (.abort .typeError))
  | .handle e rows => fun s env => raiseOr (layer recur e s env) fun t v =>
    if canMatch env.c t.refs (rows.map Prod.fst) v then layerRows recur rows v v t env
    else (t,.err (.abort .typeError))
  | .typed e _ | .located e _ => layer recur e
  | .openE path e => fun s env =>
    match openEnv path env with
    | none => (s,.err (.abort .typeError))
    | some inner => layer recur e s (extendEnv inner env)
  | .assert e shape => fun s env => andThen (layer recur e s env) fun t v =>
    if checkShape env.c shape v then (t,.val v) else (t,.err (.abort .typeError))

/-- Try the rows in order. The last argument before the state is the
    exception to raise when no row applies. -/
def layerRows (recur : Recur α) : Rows → Val → Val → Runner α Val
  | [], _, x => fun s _ => (s,.err (.raise x))
  | (p,none,body)::rows, v, x => fun s env =>
    if (patNames p).Nodup then
      match pmatch env.c s.refs p v [] with
      | .miss => layerRows recur rows v x s env
      | .wrong => (s,.err (.abort .typeError))
      | .hit b => layer recur body s (extend b env)
    else (s,.err (.abort .typeError))
  | (p,some guard,body)::rows, v, x => fun s env =>
    if (patNames p).Nodup then
      match pmatch env.c s.refs p v [] with
      | .miss => layerRows recur rows v x s env
      | .wrong => (s,.err (.abort .typeError))
      | .hit b => andThen (layer recur guard s (extend b env)) fun t w =>
        match asBool w with
        | some true => layer recur body t (extend b env)
        | some false =>
          if canMatch env.c t.refs (rows.map Prod.fst) v then layerRows recur rows v x t env
          else (t,.err (.abort .typeError))
        | none => (t,.err (.abort .typeError))
    else (s,.err (.abort .typeError))
end

def evalOne (e : Expr) (s : State α) (env : Env) : State α × Result Val Val :=
  layer (fun b t ρ =>
    if _h : t.clock < s.clock then evalOne b t ρ else (t,.err (.abort .timeout))) e s env
termination_by s.clock

def evaluate (s : State α) (env : Env) (es : List Expr) :=
  sequence (es.map evalOne) s env

def evalRows (rows : Rows) (v x : Val) (s : State α) (env : Env) := layerRows evalOne rows v x s env

def evaluateMatch (s : State α) (env : Env) (v : Val) (rows : Rows) (x : Val) :
    State α × Result (List Val) Val :=
  match evalRows rows v x s env with
  | (t,r) => (t,listResult r)

end Hol2Lean.CakeML.Ref
