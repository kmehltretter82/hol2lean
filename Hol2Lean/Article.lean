import Hol2Lean.Kernel
import Std.Data.HashMap.Basic

namespace Hol2Lean

inductive Token where
  | num (k : Int)
  | name (n : String)
  | op (command : String)

structure Command where
  line : Nat
  raw : String
  token : Token

def commands := ["version", "typeOp", "opType", "varType", "const", "constTerm",
  "var", "varTerm", "absTerm", "appTerm", "nil", "cons", "def", "ref", "remove",
  "axiom", "assume", "refl", "betaConv", "sym", "trans", "appThm", "absThm",
  "eqMp", "deductAntisym", "subst", "thm"]

-- Retain canonical escapes to distinguish a literal dot from a namespace separator.
private def validName : List Char → Bool
  | [] => true
  | '\\' :: c :: cs => ['.', '"', '\\'].contains c && validName cs
  | '\\' :: [] | '"' :: _ => false
  | _ :: cs => validName cs

private def globalName : List Char → Bool
  | [] => true
  | '\\' :: _ :: cs => globalName cs
  | '.' :: _ => false
  | _ :: cs => globalName cs

def decodeToken (raw : String) : Check Token := do
  if let some k := raw.toInt? then
    unless toString k == raw do throw "expected canonical decimal integer"
    return .num k
  if raw.startsWith "\"" then
    let n := ((raw.drop 1).dropEnd 1).toString
    unless raw.length ≥ 2 && raw.endsWith "\"" && validName n.toList do
      throw "expected quoted OpenTheory name"
    return .name n
  unless commands.contains raw do throw "unknown command, expected supported v6 command"
  return .op raw

def decode (input : String) : Check (Array Command) := do
  let mut out : Array Command := #[]
  for raw in input.splitOn "\n", line in [1:input.length+2] do
    if raw.startsWith "#" || raw.isEmpty then continue
    let token ← (decodeToken raw).mapError (s!"line {line} ({raw}): " ++ ·)
    out := out.push ⟨line, raw, token⟩
  match out[0]?, out[1]? with
  | some ⟨_,_,.num 6⟩, some ⟨_,_,.op "version"⟩ => return out
  | _, _ => throw "line 1 (version): expected explicit article version 6"

inductive Obj where
  | num (n : Int)
  | name (n : String)
  | op (n : String)
  | const (n : String)
  | ty (t : Ty)
  | var (v : Var)
  | term (t : Term)
  | objs (xs : List Obj)
  | proof (p : Fact)

def Obj.asTerm : Obj → Check Term
  | .term t => return t
  | _ => throw "expected term"

def Obj.asTy : Obj → Check Ty
  | .ty a => return a
  | _ => throw "expected type"

def Obj.asSubst : Obj → Check Subst
  | .objs [.objs tys, .objs tms] => do
    let types ← tys.mapM fun pair => do
      let .objs [.name n, .ty a] := pair | throw "expected name/type pair"
      unless globalName n.toList do throw "expected global type variable"
      return (n,a)
    let terms ← tms.mapM fun pair => do
      let .objs [.var v, .term t] := pair | throw "expected variable/term pair"
      unless v.ty == t.ty do throw "expected type-preserving term substitution"
      return (v,t)
    unless (types.map Prod.fst).eraseDups.length == types.length &&
        (terms.map Prod.fst).eraseDups.length == terms.length do
      throw "expected distinct substitution keys"
    return ⟨types,terms⟩
  | _ => throw "expected pair of substitution lists"

structure Node extends Fact where
  rule : Rule
  command : String
  deriving Inhabited

structure Export where
  line : Nat
  proof : Fact
  deriving Inhabited

structure Machine where
  stack : List Obj := []
  dict : Std.HashMap Int Obj := {}
  depth : Nat := 0
  tokens : Nat := 0
  nodes : Array Node := #[]
  exports : Array Export := #[]

abbrev VM := StateT Machine Check

private def pop (kind : String) : VM Obj := do
  let x :: xs := (← get).stack | throw s!"expected {kind} on stack"
  modify fun m => {m with stack := xs}
  return x

private def push (x : Obj) : VM Unit :=
  modify fun m => {m with stack := x :: m.stack, depth := max (m.stack.length+1) m.depth}

private def number : VM Int := do
  let .num k ← pop "integer" | throw "expected integer"
  return k

private def name : VM String := do
  let .name n ← pop "name" | throw "expected name"
  return n

private def list : VM (List Obj) := do
  let .objs xs ← pop "list" | throw "expected list"
  return xs

private def var : VM Var := do
  let .var v ← pop "variable" | throw "expected variable"
  return v

private def term : VM Term := do
  let .term t ← pop "term" | throw "expected term"
  return t

private def typeObj : VM Ty := do
  let .ty a ← pop "type" | throw "expected type"
  return a

private def proof : VM Fact := do
  let .proof p ← pop "theorem" | throw "expected theorem"
  return p

private def sequent : VM Seq := do
  let g ← term
  let hs ← liftM ((← list).mapM Obj.asTerm)
  liftM (Seq.mkChecked hs g)

private def operands (op : String) : VM Rule := do
  match op with
  | "axiom" => return .external (← sequent)
  | "assume" => return .assume (← term)
  | "refl" => return .refl (← term)
  | "betaConv" => return .betaConv (← term)
  | "sym" => return .sym (← proof)
  | "absThm" =>
    let a ← proof
    return .absThm (← var) a
  | "subst" =>
    let a ← proof
    return .subst (← liftM (← pop "substitution").asSubst) a
  | _ =>
    let b ← proof
    let a ← proof
    match op with
    | "trans" => return .trans a b
    | "appThm" => return .appThm a b
    | "eqMp" => return .eqMp a b
    | "deductAntisym" => return .deductAntisym a b
    | _ => throw "expected inference command"

private def step (c : Command) : VM Unit := do
  match c.token with
  | .num k => push (.num k)
  | .name n => push (.name n)
  | .op cmd => match cmd with
    | "version" =>
      unless (← get).tokens == 1 && (← number) == 6 do throw "expected initial version 6"
    | "nil" => push (.objs [])
    | "cons" =>
      let xs ← list
      push (.objs ((← pop "object") :: xs))
    | "def" =>
      let k ← number
      let x :: _ := (← get).stack | throw "expected object to save"
      modify fun m => {m with dict := m.dict.insert k x}
    | "ref" | "remove" =>
      let k ← number
      let some x := (← get).dict[k]? | throw s!"expected dictionary key {k}"
      if cmd == "remove" then modify fun m => {m with dict := m.dict.erase k}
      push x
    | "typeOp" => push (.op (← name))
    | "opType" =>
      let args ← liftM ((← list).mapM Obj.asTy)
      let .op n ← pop "type operator" | throw "expected type operator"
      push (.ty (← liftM (Ty.ofOp n args)))
    | "varType" =>
      let n ← name
      unless globalName n.toList do throw "expected global type variable"
      push (.ty (.param n))
    | "const" => push (.const (← name))
    | "constTerm" =>
      let t ← typeObj
      let .const n ← pop "constant" | throw "expected constant"
      push (.term (← liftM (Term.constant n t)))
    | "var" =>
      let a ← typeObj
      let n ← name
      unless globalName n.toList do throw "expected global term variable"
      push (.var ⟨n, a⟩)
    | "varTerm" => push (.term (.free (← var)))
    | "absTerm" =>
      let t ← term
      push (.term (t.abstractVar (← var)))
    | "appTerm" =>
      let x ← term
      push (.term (← liftM ((← term).apply x)))
    | "thm" =>
      let s ← sequent
      let a ← proof
      unless a.seq.same s do throw "expected matching hypotheses and conclusion"
      modify fun m => {m with exports := m.exports.push ⟨c.line,a⟩}
    | _ =>
      let r ← operands cmd
      let p ← liftM (r.check c.line)
      modify fun m => {m with nodes := m.nodes.push ⟨p,r,cmd⟩}
      push (.proof p)

private def runMachine (cs : Array Command) : Check Machine := do
  let mut m : Machine := {}
  for c in cs do
    let (_,m') ← (step c m).mapError (s!"line {c.line} ({c.raw}): " ++ ·)
    m := {m' with tokens := m.tokens + 1}
  return m

def Machine.assumptions (m : Machine) : List Seq :=
  m.nodes.toList.filterMap fun n => match n.rule with
    | .external s => some s
    | _ => none

/-- Check the link from every live export to the actual axiom commands,
    independently of the dictionary or the graph traversal used for printing. -/
def Machine.linked (m : Machine) : Bool :=
  let Γ := m.assumptions
  m.exports.toList.all fun e => e.proof.imports.all Γ.contains

private def finish : Check Machine → Check Machine
  | .error err => .error err
  | .ok m => if m.linked then .ok m else .error "unrecorded export dependency"

def execute (cs : Array Command) : Check Machine := finish (runMachine cs)

private theorem linked_of_success : ∀ (r : Check Machine) (m : Machine),
    finish r = .ok m → m.linked = true
  | .error _, _, h => nomatch h
  | .ok s, _, h =>
    if e : s.linked = true then
      let hm := Except.ok.inj ((ite_eq_left e).symm.trans h)
      hm ▸ e
    else nomatch (ite_eq_right e).symm.trans h

/-- For any decoded program, in any model of the extensional typed lambda
    calculus satisfying its external sequents, every exported sequent is valid. -/
theorem execute_sound (cs : Array Command) (m : Machine) (run : execute cs = .ok m)
    (M : Model) (imports : Inputs M m.assumptions) :
    ∀ e ∈ m.exports.toList, M.Valid e.proof.seq :=
  fun e he => e.proof.valid M fun s hs =>
    let links := linked_of_success (runMachine cs) m run
    let used := List.all_eq_true.mp links e he
    imports s (List.contains_iff_mem.mp (List.all_eq_true.mp used s hs))

def readArticle (input : String) : Check Machine := decode input >>= execute

end Hol2Lean
