import Hol2Lean.CakeML.ProgramReferences

/- Run CakeML programs with the Lean evaluator, and apply HOL4's theorems
   about well-typed programs to one of them. -/
namespace Hol2Lean.CakeML.Ref.Tests.Programs
open Candle Candle.Faithful Store Article.Programs.Facts

example : (Article.Programs.Table.table.map Meaning.Constant.name).Nodup := Article.Programs.Table.distinct
example : Meaning.Holds Article.Programs.Table.table semantics_type_sound.source := semantics_type_sound.holds
example : Meaning.Holds Article.Programs.Table.table prim_type_sound_invariants.source :=
  prim_type_sound_invariants.holds

/-- Answers every call with the bytes it got. -/
private def host : Foreign Unit := ⟨fun _ _ _ ws => .back () ws,(),[]⟩

private def name (s : String) : Name := .short (lit s)
private def var (s : String) : Expr := .var (name s)
private def int (n : Int) : Expr := .lit (.int n)
private def con (k : String) (es : List Expr) : Expr := .con (some (name k)) es
private def call (f : String) (e : Expr) : Expr := .app .call [var f,e]
private def val (x : String) (e : Expr) : Dec := .letD .none (.var (lit x)) e
private def fn (f x : String) (e : Expr) : Dec := .letrecD .none [(lit f,lit x,e)]
private def data (k : String) (cs : List (String × List AstTy)) : Dec :=
  .typeD .none [([],lit k,cs.map fun c => (lit c.1,c.2))]
private def tint : AstTy := .app [] (name "int")

private inductive Seen where
  | int (n : Int) | raised (stamp : Option Stamp) | wrong | timeout | other | unbound
  deriving DecidableEq

private def noMessage : EvalOracle := fun _ => (none,fun _ _ _ => 0)

/-- Run a program from CakeML's initial state and look at one variable. -/
private def look (ds : List Dec) (x : Name := name "y") (clock := 9) (evalState : Option EvalState := none)
    (evalOracle := noMessage) : Seen :=
  match initialState host with
  | none => .other
  | some (s,env) =>
    match evaluateDecs {s with clock,evalState,evalOracle} env ds with
    | (_,.val inner) => match resolve inner.v x with
      | some (.lit (.int n)) => .int n
      | some _ => .other
      | none => .unbound
    | (_,.err (.raise (.con k _))) => .raised k
    | (_,.err (.abort .typeError)) => .wrong
    | (_,.err (.abort .timeout)) => .timeout
    | _ => .other

-- Declarations run in order. A function keeps the variables it was defined with.
#guard look [val "y" (int 1),val "y" (int 2)] == .int 2
#guard look [val "x" (int 1),fn "f" "z" (var "x"),val "x" (int 2),val "y" (call "f" (int 0))] == .int 1
#guard look [val "r" (.app .alloc [int 1]),.letD .none .any (.app .write [var "r",int 7]),
  val "y" (.app .read [var "r"])] == .int 7
#guard look [val "y" (var "y")] == .wrong
-- A pattern that does not match raises Bind. Its variables must be distinct.
#guard look [.letD .none (.lit (.int 1)) (int 2)] == .raised (some (.exnStamp 0))
#guard look [.letD .none (.con none [.var (lit "y"),.var (lit "y")]) (.con none [int 1,int 2])] == .wrong

-- Modules hide their names until they are opened.
private def m : Dec := .modD (lit "M") [val "x" (int 5),.modD (lit "N") [val "x" (int 6)]]
#guard look [m,val "y" (.var (.long (lit "M") (name "x")))] == .int 5
#guard look [m,val "y" (.var (.long (lit "M") (.long (lit "N") (name "x"))))] == .int 6
#guard look [m,val "y" (var "x")] == .wrong
#guard look [m,.openD .none [lit "M"],val "y" (var "x")] == .int 5
#guard look [m,.openD .none [lit "M",lit "N"],val "y" (var "x")] == .int 6
#guard look [m,.openD .none [lit "N"]] == .wrong
#guard look [m] (.long (lit "M") (name "x")) == .int 5

-- The first part of a local declaration is visible in the second part only.
private def loc : Dec := .localD [val "x" (int 3)] [val "y" (var "x")]
#guard look [loc] == .int 3
#guard look [loc] (name "x") == .unbound
#guard look [loc,val "z" (var "x")] == .wrong

-- Datatypes and exceptions get fresh stamps, also when a name is used again.
private def box := data "t" [("A",[]),("B",[tint])]
private def unbox : Dec := .letD .none (.con (some (name "B")) [.var (lit "y")]) (var "v")
#guard look [box,val "v" (con "B" [int 4]),unbox] == .int 4
#guard look [box,val "v" (con "A" []),unbox] == .raised (some (.exnStamp 0))
#guard look [box,val "v" (con "B" [int 4]),box,unbox] == .wrong
#guard look [data "t" [("A",[]),("A",[])]] == .wrong
#guard look [.exnD .none (lit "E") [tint],val "y" (.raise (con "E" [int 3]))] == .raised (some (.exnStamp 4))
#guard look [.exnD .none (lit "E") [tint],val "y" (.handle (.raise (con "E" [int 3]))
  [(.con (some (name "E")) [.var (lit "n")],none,var "n")])] == .int 3
#guard look [.exnD .none (lit "E") [],.exnD .none (lit "E") [],val "y" (.raise (con "E" []))] ==
  .raised (some (.exnStamp 5))

-- A wrong constructor is found when a function is declared, not when it is called.
#guard look [fn "f" "x" (con "B" [])] == .wrong
#guard look [box,fn "f" "x" (con "B" [])] == .wrong
#guard look [box,fn "f" "x" (con "B" [var "x"]),val "y" (int 1)] == .int 1
#guard look [.letrecD .none [(lit "f",lit "x",int 1),(lit "f",lit "x",int 2)]] == .wrong

-- Type abbreviations do nothing at run time. Without Eval, Denv is an error.
#guard look [.abbrevD .none [] (lit "t") tint,val "y" (int 1)] == .int 1
#guard look [.envD (lit "y")] == .wrong

private def evalState : EvalState := ⟨fun _ => none,(2,5,3),fun _ _ => false,true,.con none [],[]⟩
#guard match evaluateDecs {startState host with evalState := some evalState} startEnv [.envD (lit "y")] with
  | (s,.val inner) => match resolve inner.v (name "y"),s.evalState.map (·.counter) with
    | some (.env e (2,5)),some (2,6,3) => (resolve e.c (name "::")).isSome
    | _,_ => false
  | _ => false

-- Unchecked accesses fail where the checked ones raise Subscript.
private def app (op : Op) (es : List Expr) : Expr := .app op es
private def ignore (e : Expr) : Dec := .letD .none .any e
private def code (e : Expr) : Expr := app (.convert .char .int) [e]
private def text (s : String) : Expr := .lit (.str (lit s))
private def subscript : Seen := .raised (some (.exnStamp 3))

#guard look [val "y" (code (app .strsub [text "ab",int 1]))] == .int 98
#guard look [val "y" (code (app .strsubUnsafe [text "ab",int 1]))] == .int 98
#guard look [val "y" (code (app .strsub [text "ab",int 2]))] == subscript
#guard look [val "y" (code (app .strsubUnsafe [text "ab",int 2]))] == .wrong
#guard look [val "y" (code (app .strsubUnsafe [text "ab",int (-1)]))] == .wrong

private def pairOf (a b : Int) : List Dec := [val "a" (app .aallocFixed [int a,int b])]
#guard look (pairOf 4 5 ++ [val "y" (app .asub [var "a",int 1])]) == .int 5
#guard look (pairOf 4 5 ++ [val "y" (app .asubUnsafe [var "a",int 1])]) == .int 5
#guard look (pairOf 4 5 ++ [val "y" (app .asub [var "a",int 2])]) == subscript
#guard look (pairOf 4 5 ++ [val "y" (app .asubUnsafe [var "a",int 2])]) == .wrong
#guard look (pairOf 4 5 ++ [ignore (app .aupdateUnsafe [var "a",int 0,int 6]),val "y" (app .asub [var "a",int 0])]) == .int 6
#guard look (pairOf 4 5 ++ [val "y" (app .aupdateUnsafe [var "a",int 2,int 6])]) == .wrong
#guard look (pairOf 4 5 ++ [val "v" (app .copyArrVec [var "a",int 0,int 2]),
  val "y" (app .vsubUnsafe [var "v",int 1])]) == .int 5

private def byteArray : Dec := val "b" (app .aw8alloc [int 2,app (.convert .int (.word .w8)) [int 7]])
#guard look [byteArray,val "y" (app .aw8subUnsafe [var "b",int 1])] == .other
#guard look [byteArray,val "y" (app .aw8subUnsafe [var "b",int 2])] == .wrong
#guard look [byteArray,val "y" (app .aw8updateUnsafe [var "b",int 2,app .aw8sub [var "b",int 0]])] == .wrong
#guard look [byteArray,val "y" (app .aw8subBitUnsafe [var "b",int 16])] == .wrong
#guard look [byteArray,val "y" (app .aw8subBit [var "b",int 16])] == subscript
#guard look [byteArray,val "y" (app .xorAw8StrUnsafe [var "b",text "abc"])] == .wrong
#guard look [byteArray,ignore (app .xorAw8StrUnsafe [var "b",text "a"]),val "y" (app .aw8length [var "b"])] == .int 2
example (u v w : Byte) : xorBytes [u] [v,w] = some [Words.differ u v,w] := rfl

-- Integers for an index must fit into 31 bits, or within the limit from a collection.
private def add (es : List Expr) : List Dec := [val "y" (app (.unsafeIndexArith .add) es)]
#guard look (add [int (2 ^ 29),int (2 ^ 29 - 1)]) == .int (2 ^ 30 - 1)
#guard look (add [int (2 ^ 29),int (2 ^ 29)]) == .wrong
#guard look (add [int (-2 ^ 30),int 0]) == .int (-2 ^ 30)
#guard look (add [int 31,int 1,text "a"]) == .int 32
#guard look (add [int 32,int 1,text "a"]) == .wrong
#guard look (add [int 33,int (-1),text "a"]) == .wrong
#guard look (pairOf 4 5 ++ add [int 511,int 1,var "a"]) == .int 512
#guard look (pairOf 4 5 ++ add [int 511,int 2,var "a"]) == .wrong
#guard look (add [int 1,int 1,int 1]) == .wrong
#guard look [val "y" (app (.unsafeIndexArith (.div .down)) [int 7,int 0])] == .raised (some (.exnStamp 2))
private def less (a b : Int) : List Dec :=
  [val "y" (.ifE (app (.unsafeIndexTest (.compare .lt)) [int a,int b]) (int 1) (int 0))]
#guard look (less 3 4) == .int 1
#guard look (less 4 3) == .int 0
#guard look (less 4 (2 ^ 30)) == .wrong

-- Eval decodes a value to declarations and runs them. Here `7` stores 7 in
-- the reference `r`, `(7)` defines `x` as 7, and `()` stores `x` in `r`.
private def store (e : Expr) : List Dec := [ignore (app .write [var "r",e])]
private def decode : Val → Option (List Dec)
  | .lit (.int n) => some (store (int n))
  | .con none [.lit (.int n)] => some [val "x" (int n)]
  | .con none [] => some (store (var "x"))
  | .lit (.str _) => some [ignore (.raise (con "Bind" []))]
  | _ => none
private def tuple (es : List Expr) : Expr := .con none es
private def eval (env code : Expr) : Expr := app .eval [env,code]
private def both (a b : Pat) (e : Expr) : Dec := .letD .none (.con none [a,b]) e
private def named (x : String) : Pat := .var (lit x)

private def session (ds : List Dec) (clock := 9) (evalOracle := noMessage) : Seen :=
  look ([val "r" (app .alloc [int (-1)]),.envD (lit "e")] ++ ds ++ [val "y" (app .read [var "r"])]) (clock := clock)
    (evalState := some ⟨decode,(0,0,1),fun _ _ => true,false,.con none [],[]⟩) (evalOracle := evalOracle)

#guard session [] == .int (-1)
#guard session [ignore (eval (var "e") (int 7))] == .int 7
#guard session [ignore (eval (var "e") (int 7))] (clock := 0) == .timeout
-- The result contains the environment with the new names.
#guard session [both (named "f") .any (eval (var "e") (tuple [int 4])),ignore (eval (var "f") (tuple []))] == .int 4
#guard session [both (named "f") .any (eval (var "e") (tuple [int 4])),ignore (eval (var "e") (tuple []))] == .wrong
-- Eval needs an environment and code that it can decode, and code must be data.
#guard session [ignore (eval (int 1) (int 7))] == .wrong
#guard session [ignore (eval (var "e") (tuple [int 1,int 2]))] == .wrong
#guard session [ignore (eval (var "e") (var "r"))] == .wrong
#guard look [ignore (eval (int 1) (int 7))] == .wrong
-- It can be initialised once.
private def start : Dec := ignore (app .eval [tuple [int 1,int 2]])
#guard session [start,ignore (eval (var "e") (int 7))] == .int 7
#guard session [start,start] == .wrong
-- Exceptions pass through. The empty message of the oracle stands for a default one.
#guard session [ignore (eval (var "e") (text ""))] == .raised (some (.exnStamp 0))
#guard session [ignore (.handle (eval (var "e") (text "")) [(.any,none,app .write [var "r",int 3])])] == .int 3
private def refuse (message : String) : EvalOracle := fun _ => (some (lit message),fun _ _ _ => 0)
private def message : List Dec := both .any (named "m") (eval (var "e") (int 7)) :: store (app .strlen [var "m"])
#guard session message == .int 0
#guard session message (evalOracle := refuse "no") == .int 2
#guard session message (evalOracle := refuse "") == .int 14
-- Environments have a generation and a number. A call starts a generation,
-- and the old one continues after it, also after an exception.
private def number (e : Expr) : List Dec := [both (named "gen") (named "id") (app .envId [e])] ++
  store (app (.arith .add .int) [app (.arith .mul .int) [int 10,var "gen"],var "id"])
#guard session (number (var "e")) == .int 0
#guard session (number (tuple [int 4,int 2])) == .int 42
#guard session ([both (named "f") .any (eval (var "e") (int 7))] ++ number (var "f")) == .int 10
#guard session ([ignore (eval (var "e") (int 7)),.envD (lit "f")] ++ number (var "f")) == .int 1
#guard session ([ignore (eval (var "e") (int 7)),both (named "f") .any (eval (var "e") (int 7))] ++ number (var "f")) == .int 20
#guard session ([ignore (.handle (eval (var "e") (text "")) [(.any,none,int 0)]),.envD (lit "f")] ++ number (var "f")) == .int 1

-- Running `checkProp` does not end, so the tests that force a thunk are proofs.
private def delayed (e : Expr) : Cell Val := .thunk .pending (.closure startEnv (lit "u") e)
private def ready (v : Val) : Cell Val := .thunk .evaluated v
private def holding (c : Cell Val) (clock : Nat) : State Unit := {startState host with refs := [c],clock}
private def there : Val := .loc False 0
private def three : Val := .lit (.int 3)

private theorem forceReady (n) : force evalOne (holding (ready three) n) [there] = (holding (ready three) n,.val three) := by
  simp [force,destThunk,holding,ready,there,CakeML.lookup]

/-- Forcing a pending thunk calls its function and keeps the value. -/
private theorem forcePending (n) : force evalOne (holding (delayed (int 3)) (n + 1)) [there] =
    (holding (ready three) n,.val three) := by
  rw [evalFixed]
  simp [force,destThunk,holding,ready,there,CakeML.lookup,delayed,doOpApp,int,layer,andThen,decClock,updateThunk,
    writeThunk,three]

example : force evalOne (holding (delayed (int 3)) 0) [there] =
    (holding (delayed (int 3)) 0,.err (.abort .timeout)) := by
  simp [force,destThunk,holding,there,CakeML.lookup,delayed,doOpApp]

/-- An exception leaves the thunk as it was. -/
example (n) : force evalOne (holding (delayed (.raise (int 3))) (n + 1)) [there] =
    (holding (delayed (.raise (int 3))) n,.err (.raise three)) := by
  rw [evalFixed]
  simp [force,destThunk,holding,there,CakeML.lookup,delayed,doOpApp,int,layer,andThen,decClock,three]

-- Only a location without equality is a thunk. Equality must not compare it.
example (s : State Unit) : force evalOne {s with refs := [ready three]} [.loc True 0] =
    ({s with refs := [ready three]},.err (.abort .typeError)) := by
  simp [force,destThunk,ready,CakeML.lookup]
example : checkEq there there = none := by simp [checkEq,there]
-- A thunk never holds another thunk as its value, and its value stays.
example (e) : updateThunk [there] [delayed e] [there] = none := by
  simp [updateThunk,destThunk,there,delayed,CakeML.lookup]
example : doApp ([ready three],host) (.thunk (.update .pending)) [there,three] = none := by
  simp [doApp,thunkOp,there,ready,three,badUpdate,writeThunk,CakeML.lookup]
example (e) : doApp ([delayed e],host) (.thunk (.update .evaluated)) [there,three] =
    some (([ready three],host),.val (.con none [])) := by
  simp [doApp,thunkOp,there,delayed,ready,three,badUpdate,destThunk,writeThunk,CakeML.lookup]

private def delay : Dec := val "t" (app (.thunk (.alloc .pending)) [.fn (lit "u") (int 3)])
#guard look [delay] (name "t") == .other

private theorem next {d ds env first} {s t : State Unit} (h : runDec evalOne d s env = (t,.val first)) :
    runDecs evalOne (d::ds) s env = andThen (runDecs evalOne ds t (extendEnv first env)) fun u rest =>
      (u,.val (extendEnv rest first)) := by simp only [runDecs,h,andThen]

example : ∃ s inner, evaluateDecs {startState host with clock := 1} startEnv [delay,val "y" (app (.thunk .force) [var "t"])] =
    (s,.val inner) ∧ resolve inner.v (name "y") = some three ∧ s.refs = [ready three] := by
  let env : Env := extendEnv ⟨fromList [(lit "t",there)],nsEmpty⟩ startEnv
  have first : runDec evalOne delay {startState host with clock := 1} startEnv =
      (holding (.thunk .pending (.closure startEnv (lit "u") (int 3))) 1,.val ⟨fromList [(lit "t",there)],nsEmpty⟩) := by
    rw [evalFixed]; with_unfolding_all rfl
  have forced : evalOne (app (.thunk .force) [var "t"]) (holding (delayed (int 3)) 1) env =
      (holding (ready three) 0,.val three) := by
    refine (evalApp _ _ _ _).trans ?_
    rw [show evaluate (holding (delayed (int 3)) 1) env [var "t"].reverse = (holding (delayed (int 3)) 1,.val [there]) by
      rw [evaluate,evalFixed]; with_unfolding_all rfl]
    exact forcePending 0
  have ok : (patNames (.var (lit "y"))).Nodup ∧ checkCtors env.c (app (.thunk .force) [var "t"]) :=
    ⟨by simp [patNames],by with_unfolding_all rfl⟩
  have second : runDec evalOne (val "y" (app (.thunk .force) [var "t"])) (holding (delayed (int 3)) 1) env =
      (holding (ready three) 0,.val ⟨fromList [(lit "y",three)],nsEmpty⟩) := by
    simp only [val,runDec,ite_eq_left ok,forced,andThen]
    with_unfolding_all rfl
  rw [evaluateDecs,next first,show extendEnv ⟨fromList [(lit "t",there)],nsEmpty⟩ startEnv = env from rfl]
  exact ⟨_,_,congrArg (andThen · _) (next second),by with_unfolding_all rfl,rfl⟩

-- Each call of a function takes one tick.
#guard look [fn "f" "x" (call "f" (var "x")),val "y" (call "f" (int 0))] (clock := 50) == .timeout
#guard look [fn "f" "x" (var "x"),val "y" (call "f" (int 1))] (clock := 0) == .timeout
#guard look [fn "f" "x" (var "x"),val "y" (call "f" (int 1))] (clock := 1) == .int 1

-- A datatype with a parameter, an exception, and a module whose function
-- uses a hidden reference. The last declaration calls it in a pattern.
private def trees : List TypeDef := [([lit "'a"],lit "tree",[(lit "Leaf",[]),
  (lit "Node",[.app [.var (lit "'a")] (name "tree"),.var (lit "'a")])])]
private def tree : Dec := .typeD .none trees
private def cell : Dec := .modD (lit "Cell") [.localD [val "r" (.app .alloc [int 1])]
  [fn "put" "x" (.letE none (.app .write [var "r",var "x"]) (.app .read [var "r"]))]]
private def last : Dec := .letD .none (.con (some (name "Node")) [.any,.var (lit "y")])
  (con "Node" [con "Leaf" [],call "put" (int 7)])
private def program : List Dec := [tree,.exnD .none (lit "Stop") [tint],cell,.openD .none [lit "Cell"],last]

#guard look program == .int 7
#guard look program (clock := 0) == .timeout

private def Ttree (a : Ty) : Ty := .app [a] 100

private theorem isInt {n} : checkFree n [] Tint := by simp [Tint,checkFree]
private theorem isRef {n} : checkFree n [] (Tref Tint) := by simp [Tref,Tint,checkFree]

private theorem typedVar {g d t} (x : String) (found : lookupVar (name x) d g = some (0,t)) :
    Typed g d (var x) t := by
  simpa only [subEmpty,var] using Typed.var (args := []) rfl (fun _ => nofun) found

private theorem innermost {g d} (x : String) : lookupVar (name x) (.name (lit x) 0 Tint d) g = some (0,Tint) := by
  simp [lookupVar,lookupE,localLookup,name,Lib.optionCase,shift,Tint]

private theorem apart (s : Nat → Prop) : disjoint s Lib.empty := fun _ _ => False.elim
private theorem noIds : Lib.union (Lib.empty : Nat → Prop) Lib.empty = Lib.empty := by
  funext; simp [Lib.union,Lib.empty]

private theorem found {A : Type} {l : List (MLString × A)} {s : Names A} {x : String} {v}
    (h : Lib.lookup l (lit x) = some v) : nsLookup (nsAppend (fromList l) s) (name x) = some v := by
  rw [nsLookupAppend]
  simp [name,fromList,nsLookup,h]

/-- Opening the module that was just defined gives back its contents. -/
private theorem opened {m : MLString} {o g : TypeEnv} : openTypes [m] (extendTypes (liftTypes m o) g) = some o := by
  obtain ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ := g
  simp [openTypes,nsOpen,Lib.cond,nsLookupMod,extendTypes,liftTypes,nsLift,nsAppend,Lib.lookup,Lib.optionCase]

/-- Most declarations define no datatype. -/
private theorem plain {g : TypeEnv} {d ds o u} (h : TypedDec False g d Lib.empty o)
    (t : TypedDecs False (extendTypes o g) ds Lib.empty u) : TypedDecs False g (d::ds) Lib.empty (extendTypes u o) := by
  simpa only [noIds] using TypedDecs.cons h t (apart _)

private theorem typedCell {g} : TypedDec False g cell Lib.empty
    (liftTypes (lit "Cell") ⟨fromList [(lit "put",0,Tfn Tint Tint)],nsEmpty,nsEmpty⟩) := by
  have ref : TypedDec False g (val "r" (.app .alloc [int 1])) Lib.empty
      ⟨fromList [(lit "r",0,Tref Tint)],nsEmpty,nsEmpty⟩ :=
    .mono (t := Tref Tint) nofun (by simp [patNames]) (.var isRef)
      (.app (.cons (t := Tint) .lit .nil) ⟨_,rfl,rfl⟩ isRef)
  have put {g : TypeEnv} (r : nsLookup g.v (name "r") = some (0,Tref Tint)) : TypedDec False g
      (fn "put" "x" (.letE none (.app .write [var "r",var "x"]) (.app .read [var "r"]))) Lib.empty
      ⟨fromList [(lit "put",0,Tfn Tint Tint)],nsEmpty,nsEmpty⟩ :=
    .letrecD (n := 0) (bs := [(lit "put",Tfn Tint Tint)]) (.cons (by simp [Tfn,Tint,checkFree]) (.letE (a := Ttup [])
      (.app (.cons (typedVar "r" r) (.cons (typedVar "x" (innermost "x")) .nil)) ⟨Tint,rfl,rfl⟩
        (by simp [Ttup,checkFree]))
      (.app (.cons (typedVar "r" r) .nil) rfl isInt)) .nil rfl) nofun
  have whole := TypedDec.localD (plain ref .nil) (plain (put (found (by simp [Lib.lookup]))) .nil) (apart _)
  rw [noIds] at whole
  exact .modD (plain whole .nil)

private theorem typedLast {g : TypeEnv} (leaf : nsLookup g.c (name "Leaf") = some ([lit "'a"],[],100))
    (node : nsLookup g.c (name "Node") = some ([lit "'a"],[Ttree (.var (lit "'a")),.var (lit "'a")],100))
    (put : nsLookup g.v (name "put") = some (0,Tfn Tint Tint)) :
    TypedDec False g last Lib.empty ⟨fromList [(lit "y",0,Tint)],nsEmpty,nsEmpty⟩ := by
  have fields : specialize [lit "'a"] [Tint] [Ttree (.var (lit "'a")),.var (lit "'a")] = [Ttree Tint,Tint] := by
    simp [specialize,Ttree,substType,fupdateList,flookup_update,Lib.optionCase]
  have args {n} : ∀ a ∈ [Tint], checkFree n [] a := by simp [isInt]
  have small {n} : checkFree n [] (Ttree Tint) := by simp [Ttree,checkFree,isInt]
  have pat : TypedPat 0 g (.con (some (name "Node")) [.any,.var (lit "y")]) (Ttree Tint) [(lit "y",Tint)] :=
    .con (args := [Tint]) args rfl (by rw [fields]; exact .cons (.any small) (.cons (.var isInt) .nil)) node
  have empty : Typed g .empty (con "Leaf" []) (Ttree Tint) := .con (args := [Tint]) args rfl .nil leaf
  have called : Typed g .empty (call "put" (int 7)) Tint :=
    .app (.cons (typedVar "put" put) (.cons .lit .nil)) ⟨_,rfl⟩ isInt
  exact .mono nofun (by simp [patNames,patsNames]) pat
    (.con (args := [Tint]) args rfl (by rw [fields]; exact .cons empty (.cons called .nil)) node)

private def treeTypes : TypeEnv := ⟨nsEmpty,
  fromList [(lit "Node",[lit "'a"],[Ttree (.var (lit "'a")),.var (lit "'a")],100),(lit "Leaf",[lit "'a"],[],100)],
  fromList [(lit "tree",[lit "'a"],Ttree (.var (lit "'a")))]⟩

private theorem typedTree : TypedDec False initialTypes tree (Lib.listSet [100]) treeTypes := by
  have known : nsLookup (nsAppend (fromList [(lit "tree",[lit "'a"],Ttree (.var (lit "'a")))]) initialTypes.t)
      (name "tree") = some ([lit "'a"],Ttree (.var (lit "'a"))) := found (by simp [Lib.lookup])
  have self : flookup (alistToFmap [(lit "'a",Ty.var (lit "'a"))]) (lit "'a") = some (.var (lit "'a")) :=
    (flookup_eq _ _ _).mpr (.inl ⟨rfl,rfl⟩)
  have field : astType (nsAppend (fromList [(lit "tree",[lit "'a"],Ttree (.var (lit "'a")))]) initialTypes.t)
      (.app [.var (lit "'a")] (name "tree")) = Ttree (.var (lit "'a")) := by
    rw [astType,known]
    simp [Lib.optionCase,Ttree,substType,astType,self]
  have ctors : ctorTypes (nsAppend (fromList (typeNames trees [100])) initialTypes.t) trees [100] = treeTypes.c := by
    rw [show typeNames trees [100] = [(lit "tree",[lit "'a"],Ttree (.var (lit "'a")))] from rfl]
    simp only [trees,ctorTypes,List.map,field,astType]
    rfl
  have whole : TypedDec False initialTypes tree (Lib.listSet [100]) _ := .typeD (ts := trees) (by simp)
    (by simp (decide := true) [disjoint,Lib.listSet,reservedTypes,primitiveTypes])
    (by simpa (decide := true) [trees,checkTypes,astFree,astNames,typeNames,Ttree,Lib.optionCase] using known ▸ rfl) rfl
  rw [ctors] at whole
  exact whole

private theorem programTyped : ∃ ids o, TypedDecs False initialTypes program ids o ∧
    disjoint ids (Lib.listSet [Tlist_num,Tbool_num,Texn_num]) := by
  refine ⟨_,_,.cons typedTree (plain (.exnD ?free ?names) (plain typedCell (plain (.openD opened)
    (plain (typedLast ?leaf ?node ?put) .nil)))) (apart _),?ids⟩
  case ids => simp (decide := true) [disjoint,Lib.union,Lib.empty,Lib.listSet]
  case free => simp [tint,astFree]
  case names =>
    simp (decide := true) [tint,astNames,treeTypes,extendTypes,nsLookupAppend,name,fromList,nsLookup,Lib.lookup,
      initialTypes,Lib.optionCase]
  all_goals simp (decide := true) [treeTypes,extendTypes,liftTypes,nsLift,nsSing,nsBind,nsEmpty,nsLookupAppend,
    name,fromList,nsLookup,Lib.lookup]

/-- CakeML's two theorems cover the program from its start to its end. -/
private theorem programSafe {s env b} (start : initialState host = some (s,env))
    (run : programBehaves s env program b) : b ≠ .fail := by
  obtain ⟨ids,o,typed,free⟩ := programTyped
  obtain ⟨c,inv,_⟩ := prim_type_sound_invariants Unit host ids s env
    ⟨by rw [start]; rfl,fun i mem used => free i mem (by simpa [Lib.listSet,Lib.insert,Lib.empty] using used)⟩
  exact semantics_type_sound Unit s env program b False c fempty initialTypes o ids ⟨run,typed,inv⟩

-- One layer runs an expression up to the first call, two layers run one call.
private theorem programRun : ∃ inner, runProgram (startState host) startEnv 1 program = (host,.val inner) ∧
    resolve inner.v (name "y") = some (.lit (.int 7)) := by
  rw [runProgram,evaluateDecs,evalFixed,evalFixed]
  exact ⟨_,by with_unfolding_all rfl,by with_unfolding_all rfl⟩

example : programBehaves (startState host) startEnv program (.terminate .success []) := by
  obtain ⟨_,run,_⟩ := programRun
  exact ⟨_,_,1,_,_,run,⟨nofun,rfl⟩,rfl,nofun⟩

-- A program that prints one byte again and again.
private def zero : Byte := Words.ofNat 0
private def step : Expr :=
  .letE none (.app (.ffi (lit "put")) [.lit (.str (lit "")),var "a"]) (call "f" (var "x"))
private def noisy : List Dec := [val "a" (.app .aw8alloc [int 1,.lit (.word8 zero)]),fn "f" "x" step,
  .letD .none .any (call "f" (int 0))]
private def printed : Event := ⟨.external (lit "put"),[],[(zero,zero)]⟩

private def outer : Env := extendEnv ⟨fromList [(lit "a",.loc True 0)],nsEmpty⟩ startEnv
private def funs : Funs Expr := [(lit "f",lit "x",step)]
private def inside : Env := {outer with v := nsBind (lit "x") (.lit (.int 0)) (buildRecEnv funs outer outer.v)}
private def during (p : Nat → Nat → Bool) (o : EvalOracle) (clock : Nat) (events : List Event) : State Unit :=
  {startState host with refs := [.bytes [zero]],ffi := {host with events},clock,ptrEq := p,evalOracle := o}

private theorem stepRuns (p o) : ∀ n events, evalOne step (during p o n events) inside =
    (during p o 0 (events ++ List.replicate (n + 1) printed),.err (.abort .timeout))
  | 0, _ => (unfoldClock _ _ _).1.trans (by with_unfolding_all rfl)
  | n + 1, events => by
    have once : layer evalOne step (during p o (n + 1) events) inside =
        evalOne step (during p o n (events ++ [printed])) inside := by with_unfolding_all rfl
    rw [(unfoldClock _ _ _).1,once,stepRuns p o n,List.append_assoc]
    rfl

private theorem after {d ds env first e} {s t u : State Unit} (h : runDec evalOne d s env = (t,.val first))
    (rest : runDecs evalOne ds t (extendEnv first env) = (u,.err e)) : runDecs evalOne (d::ds) s env = (u,.err e) := by
  simp only [runDecs,h,andThen,rest]

private theorem noisyRun (p o n) : runProgram {startState host with ptrEq := p,evalOracle := o} startEnv n noisy =
    ({host with events := List.replicate n printed},.err (.abort .timeout)) := by
  let inner : Env := extendEnv ⟨buildRecEnv funs outer nsEmpty,nsEmpty⟩ outer
  have run : evalOne (call "f" (int 0)) (during p o n []) inner =
      (during p o 0 (List.replicate n printed),.err (.abort .timeout)) := by
    refine (unfoldClock _ _ _).1.trans ?_
    cases n with
    | zero => with_unfolding_all rfl
    | succ n => exact Eq.trans (by with_unfolding_all rfl) (stepRuns p o n [])
  have ok : (patNames .any).Nodup ∧ checkCtors inner.c (call "f" (int 0)) :=
    ⟨by simp [patNames],by with_unfolding_all rfl⟩
  have last : runDecs evalOne [.letD .none .any (call "f" (int 0))] (during p o n []) inner =
      (during p o 0 (List.replicate n printed),.err (.abort .timeout)) := by
    simp only [runDecs,runDec,ite_eq_left ok,run,andThen]
  have whole := after (d := val "a" (.app .aw8alloc [int 1,.lit (.word8 zero)])) (env := startEnv)
    (s := {startState host with ptrEq := p,evalOracle := o,clock := n}) (by rw [evalFixed]; with_unfolding_all rfl)
    (after (d := fn "f" "x" step) (by with_unfolding_all rfl) last)
  simp only [runProgram,evaluateDecs,noisy,whole]
  rfl

private def forever (e : Event) : LazyList Event := ⟨fun _ => some e,nofun⟩

private theorem copies : ∀ n k, (LazyList.ofList (List.replicate n printed)).nth k = if k < n then some printed else none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => (copies n k).trans (by simp)

private theorem limit {l : LazyList Event} :
    LazyList.lub (fun t => ∃ n, t = .ofList (List.replicate n printed)) l ↔ l = forever printed := by
  have reach {u : LazyList Event} (up : ∀ t, (∃ n, t = .ofList (List.replicate n printed)) → LazyList.before t u) (k) :
      u.nth k = some printed := up _ ⟨k + 1,rfl⟩ k _ (by simp [copies])
  refine ⟨fun h => LazyList.ext fun k => reach h.1 k,?_⟩
  rintro rfl
  refine ⟨fun _ ⟨n,e⟩ k x h => ?_,fun u up k x h => (reach up k).trans h⟩
  rw [e,copies] at h
  split at h
  · exact h
  · cases h

/-- The only behaviour of the program is to print forever. -/
private theorem noisyOnly {b} : programBehaves (startState host) startEnv noisy b ↔ b = .diverge (forever printed) := by
  constructor
  · rintro ⟨p,o,h⟩
    cases b with
    | diverge trace =>
      simp only [behaves,noisyRun] at h
      exact congrArg _ (limit.mp h.2)
    | terminate how trace =>
      obtain ⟨n,_,_,run,ends,_⟩ := h
      cases (noisyRun p o n).symm.trans run
      exact absurd rfl ends.1
    | fail =>
      obtain ⟨n,h⟩ := h
      rw [noisyRun] at h
      cases h
  · rintro rfl
    refine ⟨fun _ _ => true,fun _ => default,fun n => ⟨_,noisyRun _ _ n⟩,?_⟩
    simp only [noisyRun]
    exact limit.mpr rfl

open Lean in
run_cmd do
  for n in [``programSafe,``programRun,``noisyOnly,``decs_type_sound.holds,``semantics_type_sound.holds,
      ``prim_type_sound_invariants.holds,``evaluate_decs_def.holds,``type_d_ind.holds,``forcePending,
      ``op_induction.holds,``type_op_def.holds,``do_app_def.holds,``do_eval_res_def.holds,``evaluate_def.holds] do
    discard <| Statements.checkedAxioms n
  for (consumer,law) in [(``programSafe,``semantics_type_sound),(``programSafe,``prim_type_sound_invariants),
      (``semantics_type_sound,``TypedDecs.safe),(``prim_type_sound_invariants,``initialInvariant),
      (``decs_type_sound,``decsSound)] do
    let proof := (← getConstInfo consumer).value! (allowOpaque := true)
    unless proof.getUsedConstants.contains law do throwError "{consumer} bypassed {law}"

end Hol2Lean.CakeML.Ref.Tests.Programs
