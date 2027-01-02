import Hol2Lean.CakeML.Untyped

namespace Hol2Lean.CakeML.Ref
open Candle (MLString lit)

/-- The operators with a type, except those that the evaluator handles itself. -/
def doTyped (s : StoreIO α) : Op → List Val → Option (StoreIO α × Result Val Val)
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

/-- An unchecked access fails where the checked one raises an exception. -/
def unchecked : Option (StoreIO α × Result Val Val) → Option (StoreIO α × Result Val Val)
  | some (_,.err _) => none
  | r => r

/-- All operators except those that run code or compare pointers. -/
def doApp (s : StoreIO α) : Op → List Val → Option (StoreIO α × Result Val Val)
  | .strsubUnsafe, vs => unchecked (doTyped s .strsub vs)
  | .vsubUnsafe, vs => unchecked (doTyped s .vsub vs)
  | .asubUnsafe, vs => unchecked (doTyped s .asub vs)
  | .aupdateUnsafe, vs => unchecked (doTyped s .aupdate vs)
  | .aw8subUnsafe, vs => unchecked (doTyped s .aw8sub vs)
  | .aw8updateUnsafe, vs => unchecked (doTyped s .aw8update vs)
  | .aw8subBitUnsafe, vs => unchecked (doTyped s .aw8subBit vs)
  | .aw8updateBitUnsafe, vs => unchecked (doTyped s .aw8updateBit vs)
  | .xorAw8StrUnsafe, [.loc _ k,.lit (.str str)] =>
    match CakeML.lookup k s.1 with
    | some (.bytes ws) =>
      ((xorBytes (str.bytes.map Words.charToWord) ws).bind fun us => writeBytes k us s.1).map fun store =>
        ((store,s.2),.val (.con none []))
    | _ => none
  | .aallocFixed, vs =>
    let (store,k) := alloc (.array vs) s.1
    some ((store,s.2),.val (.loc True k))
  | .unsafeIndexArith o, vs => (indexArith s.1 o vs).map fun
    | .inl x => (s,.err (.raise x))
    | .inr v => (s,.val v)
  | .unsafeIndexTest o, vs => (indexTest s.1 o vs).map fun b => (s,.val (if b then yes else no))
  | .envId, [.env _ (gen,id)] => some (s,.val (.con none [numV gen,numV id]))
  | .envId, [.con none [gen,id]] => some (s,.val (.con none [gen,id]))
  | .thunk o, vs => thunkOp s o vs
  | op, vs => doTyped s op vs

theorem typedApp {op ts t} (h : typeOp op ts t) (s : StoreIO α) (vs) : doApp s op vs = doTyped s op vs := by
  cases op <;> first | rfl | exact h.elim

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
/-- Declarations, given a way to run expressions. Each one returns only the
    names that it binds. -/
def runDec (run : Recur α) : Dec → Runner α Env
  | .letD _ p e => fun s env =>
    if (patNames p).Nodup ∧ checkCtors env.c e then
      andThen (run e s env) fun t v =>
        match pmatch env.c t.refs p v [] with
        | .miss => (t,.err (.raise bindExn))
        | .wrong => (t,.err (.abort .typeError))
        | .hit b => (t,.val ⟨fromList b,nsEmpty⟩)
    else (s,.err (.abort .typeError))
  | .letrecD _ fs => fun s env =>
    if (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs, checkCtors env.c f.2.2 then
      (s,.val ⟨buildRecEnv fs env nsEmpty,nsEmpty⟩)
    else (s,.err (.abort .typeError))
  | .typeD _ ts => fun s _ =>
    if ∀ t ∈ ts, (t.2.2.map Prod.fst).Nodup then
      ({s with nextType := s.nextType + ts.length},.val ⟨nsEmpty,buildTypes s.nextType ts⟩)
    else (s,.err (.abort .typeError))
  | .abbrevD .. => fun s _ => (s,.val ⟨nsEmpty,nsEmpty⟩)
  | .exnD _ k ts => fun s _ =>
    ({s with nextExn := s.nextExn + 1},.val ⟨nsEmpty,nsSing k (ts.length,.exnStamp s.nextExn)⟩)
  | .modD m ds => fun s env => andThen (runDecs run ds s env) fun t inner =>
    (t,.val ⟨nsLift m inner.v,nsLift m inner.c⟩)
  | .localD inner outer => fun s env => andThen (runDecs run inner s env) fun t hidden =>
    runDecs run outer t (extendEnv hidden env)
  | .envD x => fun s env =>
    match declareEnv s.evalState env with
    | none => (s,.err (.abort .typeError))
    | some (v,es) => ({s with evalState := es},.val ⟨nsSing x v,nsEmpty⟩)
  | .openD _ path => fun s env =>
    match openEnv path env with
    | none => (s,.err (.abort .typeError))
    | some inner => (s,.val inner)

def runDecs (run : Recur α) : List Dec → Runner α Env
  | [] => fun s _ => (s,.val ⟨nsEmpty,nsEmpty⟩)
  | d::ds => fun s env => andThen (runDec run d s env) fun t first =>
    andThen (runDecs run ds t (extendEnv first env)) fun u rest => (u,.val (extendEnv rest first))
end

/-- Force a thunk. A pending one runs its function and keeps the value. -/
def force (recur : Recur α) (s : State α) (vs : List Val) : State α × Result Val Val :=
  match destThunk vs s.refs with
  | .thunk .evaluated v => (s,.val v)
  | .thunk .pending f =>
    match doOpApp [f,.con none []] with
    | none => (s,.err (.abort .typeError))
    | some (env,e) =>
      if s.clock = 0 then (s,.err (.abort .timeout))
      else andThen (recur e (decClock s) env) fun t v =>
        match updateThunk vs t.refs [v] with
        | none => (t,.err (.abort .typeError))
        | some refs => ({t with refs},.val v)
  | _ => (s,.err (.abort .typeError))

/-- Initialise `Eval`, or run new declarations and return the environment
    they produce. The generation of environment numbers from before the call
    continues afterwards, except after an abort. -/
def runEval (recur : Recur α) (s : State α) (vs : List Val) : State α × Result Val Val :=
  match evalInit vs s.evalState with
  | some es => ({s with evalState := some es},.val (.con none []))
  | none => andThen (callEval vs s) fun
    | t, .inl v => (t,.val v)
    | t, .inr (env,ds) =>
      if t.clock = 0 then (t,.err (.abort .timeout))
      else match runDecs recur ds (decClock t) env with
        | (u,.val inner) =>
          match declareEnv u.evalState (extendEnv inner env) with
          | none => (u,.err (.abort .typeError))
          | some (x,es) =>
            ({u with evalState := resumeGeneration s.evalState es},.val (.con none [x,.lit (.str (lit ""))]))
        | (u,.err (.raise x)) =>
          ({u with evalState := resumeGeneration s.evalState u.evalState},.err (.raise x))
        | (u,.err (.abort a)) => (u,.err (.abort a))

def dispatch (recur : Recur α) (op : Op) (s : State α) (vs : List Val) :=
  if op = .call then
    match doOpApp vs.reverse with
    | none => (s,.err (.abort .typeError))
    | some (env,e) =>
      if s.clock = 0 then (s,.err (.abort .timeout))
      else recur e (decClock s) env
  else if op = .thunk .force then force recur s vs.reverse
  else if op = .eval then runEval recur s vs.reverse
  else if op = .ptrEq then
    match vs.reverse with
    | [v1,v2] =>
      match checkEq v1 v2 with
      | none => (s,.err (.abort .typeError))
      | some b => ({s with ptrEq := skipAnswers 1 s.ptrEq},.val (if b && s.ptrEq 0 0 then yes else no))
    | _ => (s,.err (.abort .typeError))
  else applyOp op s vs

theorem dispatchApp {op : Op} (h : op ≠ .call ∧ op ≠ .thunk .force ∧ op ≠ .eval ∧ op ≠ .ptrEq)
    (recur : Recur α) (s : State α) (vs) : dispatch recur op s vs = applyOp op s vs := by
  simp only [dispatch,h,ite_false]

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

def evaluateDecs (s : State α) (env : Env) (ds : List Dec) := runDecs evalOne ds s env

def evalRows (rows : Rows) (v x : Val) (s : State α) (env : Env) := layerRows evalOne rows v x s env

def evaluateMatch (s : State α) (env : Env) (v : Val) (rows : Rows) (x : Val) :
    State α × Result (List Val) Val :=
  match evalRows rows v x s env with
  | (t,r) => (t,listResult r)

end Hol2Lean.CakeML.Ref
