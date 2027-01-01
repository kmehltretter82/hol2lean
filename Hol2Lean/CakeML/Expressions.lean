import Hol2Lean.CakeML.Functions

/- CakeML references, higher-order functions, constructors, conditionals and
   exceptions. Variables use the general instantiation rule, including
   de Bruijn shifting through local binders. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Classical

abbrev Name := Ident MLString MLString

inductive Op where
  | alloc | read | write | call
  deriving Inhabited, DecidableEq

inductive LogOp where
  | both | either
  deriving Inhabited, DecidableEq

inductive Expr where
  | lit (l : Literal)
  | raise (e : Expr)
  | con (name : Option Name) (args : List Expr)
  | var (x : Name)
  | app (op : Op) (args : List Expr)
  | fn (x : MLString) (body : Expr)
  | log (op : LogOp) (left right : Expr)
  | ifE (test yes no : Expr)
  | letE (x : Option MLString) (bound body : Expr)
  | letrec (fs : List (MLString × MLString × Expr)) (body : Expr)
  deriving Inhabited

def literalType : Literal → Ty
  | .int _ => Tint | .char _ => Tchar | .str _ => Tstring
  | .word8 _ => Tword8 | .word64 _ => Tword64 | .float64 _ => Tdouble

def typeOp : Op → List Ty → Ty → Prop
  | .call, ts, t => ∃ a, ts = [Tfn a t,a]
  | .alloc, ts, t => ∃ a, ts = [a] ∧ t = Tref a
  | .read, ts, t => ts = [Tref t]
  | .write, ts, t => ∃ a, ts = [Tref a,a] ∧ t = Ttup []

def shift (skip inc : Nat) : Ty → Ty
  | .var x => .var x
  | .db i => if i < skip then .db i else .db (i + inc)
  | .app ts k => .app (ts.map (shift skip inc)) k

noncomputable def instantiate (skip : Nat) (args : List Ty) : Ty → Ty
  | .var x => .var x
  | .db i => if ¬ i < skip ∧ i < args.length + skip then Lib.el (i - skip) args
    else if ¬ i < skip then .db (i - args.length) else .db i
  | .app ts k => .app (ts.map (instantiate skip args)) k

def optBind (x : Option MLString) (k : Nat) (t : Ty) (d : Context) : Context :=
  match x with | none => d | some n => .name n k t d

def localLookup (x : MLString) (inc : Nat) : Context → Option (Nat × Ty)
  | .empty => none
  | .tvar n d => localLookup x (inc + n) d
  | .name y k t d => if y = x then some (k,shift k inc t) else localLookup x inc d

def lookupE (x : Name) (d : Context) : Option (Nat × Ty) :=
  match x with | .short y => localLookup y 0 d | .long .. => none

noncomputable def lookupVar (x : Name) (d : Context) (g : TypeEnv) :=
  Lib.optionCase (lookupE x d) (nsLookup g.v x) some

mutual
  inductive Typed (g : TypeEnv) : Context → Expr → Ty → Prop where
    | lit : Typed g d (.lit l) (literalType l)
    | raise : checkFree (numTvs d) [] t → Typed g d e Texn → Typed g d (.raise e) t
    | con : (∀ a ∈ args, checkFree (numTvs d) [] a) → List.length names = List.length args →
        TypedList g d es (specialize names args fields) →
        nsLookup g.c k = some (names,fields,i) → Typed g d (.con (some k) es) (.app args i)
    | tuple : TypedList g d es ts → Typed g d (.con none es) (Ttup ts)
    | var : k = List.length args → (∀ a ∈ args, checkFree (numTvs d) [] a) →
        lookupVar x d g = some (k,u) → Typed g d (.var x) (instantiate 0 args u)
    | app : TypedList g d es ts → typeOp op ts t → checkFree (numTvs d) [] t →
        Typed g d (.app op es) t
    | fn : checkFree (numTvs d) [] a → Typed g (.name x 0 a d) e b →
        Typed g d (.fn x e) (Tfn a b)
    | log : Typed g d a Tbool → Typed g d b Tbool → Typed g d (.log op a b) Tbool
    | ifE : Typed g d a Tbool → Typed g d b t → Typed g d e t → Typed g d (.ifE a b e) t
    | letE : Typed g d e a → Typed g (optBind x 0 a d) body b → Typed g d (.letE x e body) b
    | letrec : TypedFuns g (bindVars 0 bs d) fs bs → Typed g (bindVars 0 bs d) body b →
        Typed g d (.letrec fs body) b
  inductive TypedFuns (g : TypeEnv) : Context → Funs Expr → Bindings → Prop where
    | nil : TypedFuns g d [] []
    | cons : checkFree (numTvs d) [] (Tfn a b) →
        Typed g (.name x 0 a d) e b → TypedFuns g d fs bs → Lib.lookup bs f = none →
        TypedFuns g d ((f,x,e) :: fs) ((f,Tfn a b) :: bs)
  inductive TypedList (g : TypeEnv) : Context → List Expr → List Ty → Prop where
    | nil : TypedList g d [] []
    | cons : Typed g d e t → TypedList g d es ts → TypedList g d (e :: es) (t :: ts)
end

def expressions : Expressions := ⟨Expr,inferInstance,Typed⟩
def staticModel : Static := expressions.toStatic

theorem TypedFuns.functions {g d fs bs} (h : TypedFuns g d fs bs) :
    Functions expressions g d fs bs :=
  match h with
  | .nil => .nil
  | .cons free body rest fresh => .cons free body rest.functions fresh

theorem typedFunsIff {g d} {fs : Funs expressions.Expr} {bs} :
    TypedFuns g d fs bs ↔ Functions expressions g d fs bs :=
  ⟨TypedFuns.functions,fun h => by
    induction h
    case cons free body _ fresh ih => exact .cons free body ih fresh
    case nil => exact .nil⟩

def isValue : Expr → Prop
  | .lit _ | .var _ | .fn .. => True
  | .con _ es => ∀ e ∈ es, isValue e
  | _ => False

end Hol2Lean.CakeML.Ref
