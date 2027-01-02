import Hol2Lean.CakeML.Primitives

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

abbrev Val := Value Expr
abbrev Env := SemEnv Val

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

/-- Only fields observed by these evaluation clauses. Dynamic evaluation state
    is outside this model. -/
structure State (α : Type u) where
  refs : Memory Val
  ffi : Foreign α
  nextType : Nat
  nextExn : Nat
  clock : Nat
  ptrEq : Nat → Nat → Bool

instance [Nonempty α] : Nonempty (State α) :=
  Nonempty.elim (inferInstance : Nonempty (Foreign α)) fun f => ⟨⟨[],f,0,0,0,fun _ _ => true⟩⟩

def setRefs (f : Memory Val → Memory Val) (s : State α) := {s with refs := f s.refs}
def setFfi (f : Foreign α → Foreign β) (s : State α) : State β :=
  ⟨s.refs,f s.ffi,s.nextType,s.nextExn,s.clock,s.ptrEq⟩
def setVars (f : Names V → Names W) (e : SemEnv V) : SemEnv W := ⟨f e.v,e.c⟩

-- HOL4 orders the type arguments by first occurrence.
def failure {V A} (e : Err V) : Result A V := .err e

abbrev StoreIO (α : Type u) := Memory Val × Foreign α

def doApp (s : StoreIO α) : Op → List Val → Option (StoreIO α × Result Val Val)
  | .listAppend, [x1,x2] =>
    match toList x1, toList x2 with
    | some xs, some ys => some (s,.val (listToV (xs ++ ys)))
    | _, _ => none
  | .equality, [v1,v2] =>
    match checkEq v1 v2 with
    | none => none
    | some b => some (s,.val (if b then yes else no))
  | .alloc, [v] =>
    let (store,k) := alloc (.ref v) s.1
    some ((store,s.2),.val (.loc True k))
  | .read, [.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.ref v) => some (s,.val v)
    | _ => none
  | .write, [.loc _ k,v] =>
    match writeRef k v s.1 with
    | some store => some ((store,s.2),.val (.con none []))
    | none => none
  | .aw8alloc, [.lit (.int n),.lit (.word8 w)] =>
    if n < 0 then some (s,.err (.raise subscriptExn))
    else
      let (store,k) := alloc (.bytes (List.replicate n.natAbs w)) s.1
      some ((store,s.2),.val (.loc True k))
  | .aw8sub, [.loc _ k,.lit (.int i)] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      if i < 0 then some (s,.err (.raise subscriptExn))
      else if h : i.natAbs < ws.length then some (s,.val (.lit (.word8 ws[i.natAbs])))
      else some (s,.err (.raise subscriptExn))
    | _ => none
  | .aw8ScanEq, [.lit (.int start),.lit (.int stop),.lit (.word8 w),.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      if 0 ≤ start ∧ start ≤ Int.ofNat ws.length ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat ws.length then
        let pos := if stop.natAbs ≤ start.natAbs then stop.natAbs
          else start.natAbs + (splitP (fun x => checkProp (x = w)) ((ws.take stop.natAbs).drop start.natAbs)).1.length
        some (s,.val (.lit (.int (Int.ofNat pos))))
      else some (s,.err (.raise subscriptExn))
    | _ => none
  | .aw8ScanNeq, [.lit (.int start),.lit (.int stop),.lit (.word8 w),.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      if 0 ≤ start ∧ start ≤ Int.ofNat ws.length ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat ws.length then
        let pos := if stop.natAbs ≤ start.natAbs then stop.natAbs
          else start.natAbs + (splitP (fun x => checkProp (x ≠ w)) ((ws.take stop.natAbs).drop start.natAbs)).1.length
        some (s,.val (.lit (.int (Int.ofNat pos))))
      else some (s,.err (.raise subscriptExn))
    | _ => none
  | .aw8length, [.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) => some (s,.val (.lit (.int (Int.ofNat ws.length))))
    | _ => none
  | .aw8update, [.loc _ k,.lit (.int i),.lit (.word8 w)] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      if i < 0 then some (s,.err (.raise subscriptExn))
      else if i.natAbs ≥ ws.length then some (s,.err (.raise subscriptExn))
      else match writeBytes k (lupdate w i.natAbs ws) s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _ => none
  | .copyStrStr, [.lit (.str str),.lit (.int off),.lit (.int len)] =>
    some (s, match copyArray (str.bytes,off) len none with
      | none => .err (.raise subscriptExn)
      | some cs => .val (.lit (.str (.implode cs))))
  | .copyAw8Aw8, [.loc _ src,.lit (.int off),.lit (.int len),.loc _ dst,.lit (.int dstoff)] =>
    match CakeML.lookup src s.1, CakeML.lookup dst s.1 with
    | some (.bytes ws), some (.bytes ds) =>
      match copyArray (ws,off) len (some (ds,dstoff)) with
      | none => some (s,.err (.raise subscriptExn))
      | some cs => match writeBytes dst cs s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _, _ => none
  | .copyVecVec, [.vector vs,.lit (.int off),.lit (.int len)] =>
    some (s, match copyArray (vs,off) len none with
      | none => .err (.raise subscriptExn)
      | some cs => .val (.vector cs))
  | .copyVecArr, [.vector vs,.lit (.int off),.lit (.int len),.loc _ dst,.lit (.int dstoff)] =>
    match CakeML.lookup dst s.1 with
    | some (.array ws) =>
      match copyArray (vs,off) len (some (ws,dstoff)) with
      | none => some (s,.err (.raise subscriptExn))
      | some cs => match writeArray dst cs s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _ => none
  | .copyArrVec, [.loc _ src,.lit (.int off),.lit (.int len)] =>
    match CakeML.lookup src s.1 with
    | some (.array ws) =>
      some (s, match copyArray (ws,off) len none with
        | none => .err (.raise subscriptExn)
        | some cs => .val (.vector cs))
    | _ => none
  | .copyArrArr, [.loc _ src,.lit (.int off),.lit (.int len),.loc _ dst,.lit (.int dstoff)] =>
    match CakeML.lookup src s.1, CakeML.lookup dst s.1 with
    | some (.array ws), some (.array ds) =>
      match copyArray (ws,off) len (some (ds,dstoff)) with
      | none => some (s,.err (.raise subscriptExn))
      | some cs => match writeArray dst cs s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _, _ => none
  | .implode, [v] =>
    match toCharList v with
    | some cs => some (s,.val (.lit (.str (.implode cs))))
    | none => none
  | .explode, [.lit (.str str)] =>
    some (s,.val (listToV (str.bytes.map fun c => .lit (.char c))))
  | .strsub, [.lit (.str str),.lit (.int i)] =>
    if i < 0 then some (s,.err (.raise subscriptExn))
    else if h : i.natAbs < str.bytes.length then some (s,.val (.lit (.char str.bytes[i.natAbs])))
    else some (s,.err (.raise subscriptExn))
  | .strScanEq, [.lit (.int start),.lit (.int stop),.lit (.char c),.lit (.str str)] =>
    if 0 ≤ start ∧ start ≤ Int.ofNat (strlen str) ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat (strlen str) then
      some (s,.val (.lit (.int (Int.ofNat (scanEq start.natAbs stop.natAbs c str)))))
    else some (s,.err (.raise subscriptExn))
  | .strScanNeq, [.lit (.int start),.lit (.int stop),.lit (.char c),.lit (.str str)] =>
    if 0 ≤ start ∧ start ≤ Int.ofNat (strlen str) ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat (strlen str) then
      some (s,.val (.lit (.int (Int.ofNat (scanNeq start.natAbs stop.natAbs c str)))))
    else some (s,.err (.raise subscriptExn))
  | .strlen, [.lit (.str str)] =>
    some (s,.val (.lit (.int (Int.ofNat (strlen str)))))
  | .strcat, [v] =>
    match toList v with
    | some vs =>
      match vsToString vs with
      | some str => some (s,.val (.lit (.str str)))
      | none => none
    | none => none
  | .vfromList, [v] =>
    match toList v with
    | some vs => some (s,.val (.vector vs))
    | none => none
  | .vsub, [.vector vs,.lit (.int i)] =>
    if i < 0 then some (s,.err (.raise subscriptExn))
    else if h : i.natAbs < vs.length then some (s,.val vs[i.natAbs])
    else some (s,.err (.raise subscriptExn))
  | .vlength, [.vector vs] =>
    some (s,.val (.lit (.int (Int.ofNat vs.length))))
  | .aalloc, [.lit (.int n),v] =>
    if n < 0 then some (s,.err (.raise subscriptExn))
    else
      let (store,k) := alloc (.array (List.replicate n.natAbs v)) s.1
      some ((store,s.2),.val (.loc True k))
  | .aallocEmpty, [.con none []] =>
    let (store,k) := alloc (.array []) s.1
    some ((store,s.2),.val (.loc True k))
  | .asub, [.loc _ k,.lit (.int i)] =>
    match CakeML.lookup k s.1 with
    | some (.array vs) =>
      if i < 0 then some (s,.err (.raise subscriptExn))
      else if h : i.natAbs < vs.length then some (s,.val vs[i.natAbs])
      else some (s,.err (.raise subscriptExn))
    | _ => none
  | .alength, [.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.array vs) => some (s,.val (.lit (.int (Int.ofNat vs.length))))
    | _ => none
  | .aupdate, [.loc _ k,.lit (.int i),v] =>
    match CakeML.lookup k s.1 with
    | some (.array vs) =>
      if i < 0 then some (s,.err (.raise subscriptExn))
      else if i.natAbs ≥ vs.length then some (s,.err (.raise subscriptExn))
      else match writeArray k (lupdate v i.natAbs vs) s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _ => none
  | .configGC, [.lit (.int _),.lit (.int _)] =>
    some (s,.val (.con none []))
  | .arith o p, vs =>
    if ∀ v ∈ vs, checkPrim p v then
      match doArith o p vs with
      | none => none
      | some (.inl x) => some (s,.err (.raise x))
      | some (.inr v) => some (s,.val v)
    else none
  | .convert p q, [v] =>
    if checkPrim p v then
      match doConvert v p q with
      | none => none
      | some (.inl x) => some (s,.err (.raise x))
      | some (.inr w) => some (s,.val w)
    else none
  | .test o p, [v,w] =>
    match checkTest o p v w with
    | none => none
    | some b => some (s,.val (if b then yes else no))
  | .polyCompare, [v,w] =>
    match compareVal v w with
    | .typeError => none
    | .val i => some (s,.val (.lit (.int i)))
  | .ffi name, [.lit (.str conf),.loc _ k] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      match callForeign s.2 (.external name) (conf.bytes.map Words.charToWord) ws with
      | .back ffi us => match writeBytes k us s.1 with
        | none => none
        | some store => some ((store,ffi),.val (.con none []))
      | .final e => some (s,.err (.abort (.ffi e)))
    | _ => none
  | .aw8subBit, [.loc _ k,.lit (.int i)] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      if h : 0 ≤ i ∧ i.natAbs / 8 < ws.length then
        some (s,.val (if checkProp (Words.component ws[i.natAbs / 8] (i.natAbs % 8)) then yes else no))
      else some (s,.err (.raise subscriptExn))
    | _ => none
  | .aw8updateBit, [.loc _ k,.lit (.int i),v] =>
    match CakeML.lookup k s.1, asBool v with
    | some (.bytes ws), some b =>
      if h : 0 ≤ i ∧ i.natAbs / 8 < ws.length then
        let w : Byte := Words.setComponent (i.natAbs % 8) (b = true) ws[i.natAbs / 8]
        match writeBytes k (lupdate w (i.natAbs / 8) ws) s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
      else some (s,.err (.raise subscriptExn))
    | _, _ => none
  | .copyStrAw8, [.lit (.str str),.lit (.int off),.lit (.int len),.loc _ dst,.lit (.int dstoff)] =>
    match CakeML.lookup dst s.1 with
    | some (.bytes ws) =>
      match copyArray (str.bytes,off) len (some (ws.map Words.wordToChar,dstoff)) with
      | none => some (s,.err (.raise subscriptExn))
      | some cs => match writeBytes dst (cs.map Words.charToWord) s.1 with
        | none => none
        | some store => some ((store,s.2),.val (.con none []))
    | _ => none
  | .copyAw8Str, [.loc _ src,.lit (.int off),.lit (.int len)] =>
    match CakeML.lookup src s.1 with
    | some (.bytes ws) =>
      some (s, match copyArray (ws,off) len none with
        | none => .err (.raise subscriptExn)
        | some cs => .val (.lit (.str (.implode (cs.map Words.wordToChar)))))
    | _ => none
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
  else if op = .ptrEq then
    match vs.reverse with
    | [v1,v2] =>
      match checkEq v1 v2 with
      | none => (s,.err (.abort .typeError))
      | some b =>
        ({s with ptrEq := fun i j => if i = 0 then s.ptrEq 0 (j + 1) else s.ptrEq i j},
         .val (if b && s.ptrEq 0 0 then yes else no))
    | _ => (s,.err (.abort .typeError))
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
