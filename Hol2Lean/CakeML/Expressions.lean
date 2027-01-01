import Hol2Lean.CakeML.Functions

/- The reference fragment of the CakeML syntax. An application can only
   name one of the three operations below. Variables use the general
   instantiation rule, including de Bruijn shifting through local binders. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Classical

abbrev Name := Ident MLString MLString

inductive Op where
  | alloc | read | write
  deriving Inhabited, DecidableEq

inductive Expr where
  | lit (l : Literal)
  | var (x : Name)
  | app (op : Op) (args : List Expr)
  | fn (x : MLString) (body : Expr)
  | letE (x : Option MLString) (bound body : Expr)
  deriving Inhabited

def literalType : Literal → Ty
  | .int _ => Tint | .char _ => Tchar | .str _ => Tstring
  | .word8 _ => Tword8 | .word64 _ => Tword64 | .float64 _ => Tdouble

def typeOp : Op → List Ty → Ty → Prop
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
    | var : k = List.length args → (∀ a ∈ args, checkFree (numTvs d) [] a) →
        lookupVar x d g = some (k,u) → Typed g d (.var x) (instantiate 0 args u)
    | app : TypedList g d es ts → typeOp op ts t → checkFree (numTvs d) [] t →
        Typed g d (.app op es) t
    | fn : checkFree (numTvs d) [] a → Typed g (.name x 0 a d) e b →
        Typed g d (.fn x e) (Tfn a b)
    | letE : Typed g d e a → Typed g (optBind x 0 a d) body b → Typed g d (.letE x e body) b
  inductive TypedList (g : TypeEnv) : Context → List Expr → List Ty → Prop where
    | nil : TypedList g d [] []
    | cons : Typed g d e t → TypedList g d es ts → TypedList g d (e :: es) (t :: ts)
end

def expressions : Expressions := ⟨Expr,inferInstance,Typed⟩
def staticModel : Static := expressions.toStatic

end Hol2Lean.CakeML.Ref
