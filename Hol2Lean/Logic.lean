import Init

namespace Hol2Lean

-- String equality for source identifiers needs no order or classical decidability.
namespace SourceNames
scoped instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩
end SourceNames
open scoped SourceNames

abbrev Check := Except String

inductive Ty where
  | param (name : String)
  | bool
  | nat
  | fn (dom ran : Ty)
  | list (elem : Ty)
  | named (name : String)
  | binary (op : String) (left right : Ty)
  | ternary (op : String) (first second third : Ty)
  deriving DecidableEq, Inhabited

/-- Additional source symbols are opt-in. The article cannot declare its own
    interpretations. A constant has a single polymorphic type scheme. -/
structure Vocabulary where
  operators : List (String × Nat) := []
  constants : List (String × Ty) := []

def Ty.ofOp : String → List Ty → Check Ty
  | "bool", [] => .ok .bool
  | "->", [a,b] => .ok (.fn a b)
  | "HOL4.list.list", [a] | "Data.List.list", [a] => .ok (.list a)
  | "Number.Natural.natural", [] => .ok .nat
  | op, args => .error s!"expected supported type operator and arity, got {op}/{args.length}"

def Ty.vars : Ty → List String
  | .param n => [n]
  | .bool | .nat | .named _ => []
  | .fn a b | .binary _ a b => (a.vars ++ b.vars).eraseDups
  | .ternary _ a b c => ((a.vars ++ b.vars).eraseDups ++ c.vars).eraseDups
  | .list a => a.vars

def Vocabulary.typeOfOp (v : Vocabulary) (name : String) (args : List Ty) : Check Ty :=
  match v.operators.lookup name, args with
  | none, _ => Ty.ofOp name args
  | some 0, [] => return .named name
  -- A unary operator repeats its argument, which keeps the encoding injective.
  | some 1, [a] => return .binary name a a
  | some 2, [a,b] => return .binary name a b
  | some 3, [a,b,c] => return .ternary name a b c
  | _, _ => throw s!"incorrect type operator arity: {name}/{args.length}"

structure Var where
  name : String
  ty : Ty
  deriving DecidableEq, Inhabited

/-- Locally nameless terms. Bound indices count outwards from zero.
    The VM only stacks locally closed terms, including substitution images. -/
inductive Term where
  | free (v : Var)
  | bound (index : Nat) (ty : Ty)
  | const (name : String) (ty : Ty)
  | declared (name : String) (scheme ty : Ty)
  | defined (id : Nat) (args : List Ty) (rhs : Term)
  | app (f x : Term)
  | lam (dom : Ty) (body : Term)
  deriving DecidableEq, Inhabited

namespace Term

def ty : Term → Ty
  | .free v => v.ty
  | .bound _ a | .const _ a | .declared _ _ a => a
  | .defined _ _ t => t.ty
  | .lam a t => .fn a t.ty
  | .app f _ => match f.ty with
    | .fn _ b => b
    | _ => panic! "ill-typed application"

/-- Check all primitive constant instances at the point of construction. -/
def constant (n : String) (t : Ty) : Check Term := do
  let ok := match n, t with
    | "=", .fn a (.fn b .bool) => a == b
    | "select", .fn (.fn a .bool) b => a == b
    | "Number.Natural.zero", .nat | "Number.Natural.suc", .fn .nat .nat => true
    | "HOL4.bool.T", .bool => true
    | "HOL4.bool.!", .fn (.fn _ .bool) .bool => true
    | "HOL4.bool./\\\\", .fn .bool (.fn .bool .bool)
    | "HOL4.min.==>", .fn .bool (.fn .bool .bool) => true
    | "HOL4.list.NIL", .list _ => true
    | "HOL4.list.CONS", .fn a (.fn (.list b) (.list c)) => a == b && b == c
    | "HOL4.list.REVERSE", .fn (.list a) (.list b) => a == b
    | "HOL4.list.APPEND", .fn (.list a) (.fn (.list b) (.list c)) => a == b && b == c
    | _, _ => false
  unless ok do throw s!"expected interpreted constant with matching type, got {n}"
  return .const n t

def apply (f x : Term) : Check Term := do
  let .fn a _ := f.ty | throw "expected a function"
  unless a == x.ty do throw "expected argument of function domain type"
  return .app f x

def freeVars : Term → List Var
  | .free v => [v]
  | .app f x => (f.freeVars ++ x.freeVars).eraseDups
  | .lam _ b | .defined _ _ b => b.freeVars
  | _ => []

def params : Term → List String
  | .free v => v.ty.vars
  | .bound _ a | .const _ a | .declared _ _ a => a.vars
  | .defined _ _ t => t.ty.vars
  | .app f x => (f.params ++ x.params).eraseDups
  | .lam a b => (a.vars ++ b.params).eraseDups

def close (v : Var) (depth : Nat) : Term → Term
  | .free w => if v == w then .bound depth v.ty else .free w
  | .app f x => .app (close v depth f) (close v depth x)
  | .lam a b => .lam a (close v (depth+1) b)
  | .defined i args t => .defined i args (close v depth t)
  | t => t

def abstractVar (v : Var) (t : Term) := lam v.ty (close v 0 t)

/-- Only used to open the outermost binder with a locally closed argument. -/
def openAt (x : Term) (depth : Nat) : Term → Term
  | .bound i a => if i == depth then x else .bound i a
  | .app f y => .app (openAt x depth f) (openAt x depth y)
  | .lam a b => .lam a (openAt x (depth+1) b)
  | .defined i args t => .defined i args (openAt x depth t)
  | t => t

def eq (x y : Term) : Term :=
  .app (.app (.const "=" (.fn x.ty (.fn x.ty .bool))) x) y

def sides : Term → Check (Term × Term)
  | .app (.app (.const "=" _) x) y => return (x,y)
  | _ => throw "expected an equality theorem"

end Term

structure Subst where
  types : List (String × Ty) := []
  terms : List (Var × Term) := []

def Subst.ty (s : Subst) : Ty → Ty
  | .param n => (s.types.lookup n).getD (.param n)
  | .fn a b => .fn (s.ty a) (s.ty b)
  | .list a => .list (s.ty a)
  | .named n => .named n
  | .binary n a b => .binary n (s.ty a) (s.ty b)
  | .ternary n a b c => .ternary n (s.ty a) (s.ty b) (s.ty c)
  | .bool => .bool
  | .nat => .nat

/-- Look up a free variable *after* type instantiation. Images are simultaneous. -/
def Subst.term (s : Subst) : Term → Term
  | .free v =>
    let w := { v with ty := s.ty v.ty }
    (s.terms.lookup w).getD (.free w)
  | .bound i a => .bound i (s.ty a)
  | .const n a => .const n (s.ty a)
  | .declared n scheme a => .declared n scheme (s.ty a)
  | .defined i args t => .defined i (args.map s.ty) (s.term t)
  | .app f x => .app (s.term f) (s.term x)
  | .lam a b => .lam (s.ty a) (s.term b)

/-- Match a declaration's type scheme, sharing assignments for repeated parameters. -/
private def Ty.matchInstance : Ty → Ty → Subst → Check Subst
  | .param n, a, σ => do
    if let some b := σ.types.lookup n then
      unless a == b do throw "inconsistent constant type arguments"
      return σ
    return {σ with types := (n,a) :: σ.types}
  | .fn a b, .fn c d, σ => do b.matchInstance d (← a.matchInstance c σ)
  | .list a, .list b, σ => a.matchInstance b σ
  | .named m, .named n, σ => do
    unless m == n do throw "different type names"
    return σ
  | .binary m a b, .binary n c d, σ => do
    unless m == n do throw "different type constructors"
    b.matchInstance d (← a.matchInstance c σ)
  | .bool, .bool, σ => return σ
  | .ternary m a b c, .ternary n d e f, σ => do
    unless m == n do throw "different type constructors"
    c.matchInstance f (← b.matchInstance e (← a.matchInstance d σ))
  | .nat, .nat, σ => return σ
  | _, _, _ => throw "expected instance of defined constant type"

def Ty.instanceArgs (scheme actual : Ty) : Check (List Ty) := do
  let σ ← scheme.matchInstance actual {}
  return scheme.vars.map fun n => σ.ty (.param n)

structure Definition where
  name : String
  id : Nat
  body : Term
  deriving Inhabited

def Definition.lhs (d : Definition) : Term :=
  .defined d.id (d.body.ty.vars.map Ty.param) d.body

def Definition.instantiate (d : Definition) (a : Ty) : Check Term := do
  let σ ← d.body.ty.matchInstance a {}
  let inst := σ.term d.lhs
  unless inst.ty == a do throw "incorrect defined constant instance"
  return inst

structure Seq where
  hyps : List Term
  goal : Term
  deriving DecidableEq, Inhabited

def Seq.mkChecked (hs : List Term) (g : Term) : Check Seq := do
  unless (g :: hs).all (·.ty == .bool) do throw "expected boolean sequent"
  -- Bound indices make alpha-equivalent hypotheses structurally equal.
  unless hs.Nodup do throw "expected distinct hypotheses"
  return ⟨hs,g⟩

def Seq.same (a b : Seq) : Bool :=
  a.goal == b.goal && a.hyps.all b.hyps.contains && b.hyps.all a.hyps.contains

def Seq.params (s : Seq) := ((s.goal :: s.hyps).flatMap Term.params).eraseDups
def Seq.vars (s : Seq) := ((s.goal :: s.hyps).flatMap Term.freeVars).eraseDups

end Hol2Lean
