import Hol2Lean.CakeML.Operators

/- CakeML references, higher-order functions, constructors, conditionals,
   exceptions and pattern matching. Variables use the general instantiation rule, including
   de Bruijn shifting through local binders. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Classical

inductive Op where
  | alloc | read | write | call
  | listAppend
  | vfromList | vsub | vlength | copyVecVec
  | aalloc | aallocEmpty | asub | alength | aupdate | copyVecArr | copyArrVec | copyArrArr
  | implode | explode | strsub | strlen | strcat | copyStrStr | strScanEq | strScanNeq
  | aw8alloc | aw8sub | aw8length | aw8update | copyAw8Aw8 | aw8ScanEq | aw8ScanNeq
  | configGC | equality | ptrEq
  | arith (a : Arith) (p : Prim) | convert (p q : Prim) | test (o : Test) (p : Prim) | polyCompare
  | ffi (name : MLString)
  | aw8subBit | aw8updateBit | copyStrAw8 | copyAw8Str
  -- CakeML's type system gives these no type.
  | strsubUnsafe | vsubUnsafe | asubUnsafe | aupdateUnsafe
  | aw8subUnsafe | aw8updateUnsafe | aw8subBitUnsafe | aw8updateBitUnsafe
  | xorAw8StrUnsafe | aallocFixed
  | unsafeIndexArith (a : Arith) | unsafeIndexTest (o : Test)
  | thunk (o : ThunkOp) | eval | envId
  deriving Inhabited, DecidableEq

inductive LogOp where
  | both | either
  deriving Inhabited, DecidableEq

-- Source locations have no meaning in the semantics.
inductive Locs where
  | none
  | span (first last : Int × Int)
  deriving Inhabited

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
  -- Each row has a pattern, an optional guard and a body.
  | mat (e : Expr) (rows : List (Pat × Option Expr × Expr))
  | handle (e : Expr) (rows : List (Pat × Option Expr × Expr))
  | typed (e : Expr) (t : AstTy)
  | located (e : Expr) (l : Locs)
  | openE (path : List MLString) (e : Expr)
  | assert (e : Expr) (s : Shape)
  deriving Inhabited

abbrev Rows := List (Pat × Option Expr × Expr)

def typeOp : Op → List Ty → Ty → Prop
  | .call, ts, t => ∃ a, ts = [Tfn a t,a]
  | .alloc, ts, t => ∃ a, ts = [a] ∧ t = Tref a
  | .read, ts, t => ts = [Tref t]
  | .write, ts, t => ∃ a, ts = [Tref a,a] ∧ t = Ttup []
  | .equality, ts, t | .ptrEq, ts, t => ∃ a, ts = [a,a] ∧ t = Tbool
  | .listAppend, ts, t => ∃ a, ts = [Tlist a,Tlist a] ∧ t = Tlist a
  | .vfromList, ts, t => ∃ a, ts = [Tlist a] ∧ t = Tvector a
  | .vsub, ts, t => ts = [Tvector t,Tint]
  | .vlength, ts, t => ∃ a, ts = [Tvector a] ∧ t = Tint
  | .copyVecVec, ts, t => ∃ a, ts = [Tvector a,Tint,Tint] ∧ t = Tvector a
  | .aalloc, ts, t => ∃ a, ts = [Tint,a] ∧ t = Tarray a
  | .aallocEmpty, ts, t => ts = [Ttup []] ∧ ∃ a, t = Tarray a
  | .asub, ts, t => ts = [Tarray t,Tint]
  | .alength, ts, t => ∃ a, ts = [Tarray a] ∧ t = Tint
  | .aupdate, ts, t => ∃ a, ts = [Tarray a,Tint,a] ∧ t = Ttup []
  | .copyVecArr, ts, t => ∃ a, ts = [Tvector a,Tint,Tint,Tarray a,Tint] ∧ t = Ttup []
  | .copyArrVec, ts, t => ∃ a, ts = [Tarray a,Tint,Tint] ∧ t = Tvector a
  | .copyArrArr, ts, t => ∃ a, ts = [Tarray a,Tint,Tint,Tarray a,Tint] ∧ t = Ttup []
  | .implode, ts, t => ts = [Tlist Tchar] ∧ t = Tstring
  | .explode, ts, t => ts = [Tstring] ∧ t = Tlist Tchar
  | .strsub, ts, t => ts = [Tstring,Tint] ∧ t = Tchar
  | .strlen, ts, t => ts = [Tstring] ∧ t = Tint
  | .strcat, ts, t => ts = [Tlist Tstring] ∧ t = Tstring
  | .copyStrStr, ts, t => ts = [Tstring,Tint,Tint] ∧ t = Tstring
  | .strScanEq, ts, t | .strScanNeq, ts, t => ts = [Tint,Tint,Tchar,Tstring] ∧ t = Tint
  | .aw8alloc, ts, t => ts = [Tint,Tword8] ∧ t = Tword8array
  | .aw8sub, ts, t => ts = [Tword8array,Tint] ∧ t = Tword8
  | .aw8length, ts, t => ts = [Tword8array] ∧ t = Tint
  | .aw8update, ts, t => ts = [Tword8array,Tint,Tword8] ∧ t = Ttup []
  | .copyAw8Aw8, ts, t => ts = [Tword8array,Tint,Tint,Tword8array,Tint] ∧ t = Ttup []
  | .aw8ScanEq, ts, t | .aw8ScanNeq, ts, t => ts = [Tint,Tint,Tword8,Tword8array] ∧ t = Tint
  | .configGC, ts, t => ts = [Tint,Tint] ∧ t = Ttup []
  | .arith a p, ts, t => (∀ u ∈ ts, u = primType p) ∧ t = primType p ∧ arity? a p = some ts.length
  | .convert p q, ts, t => ts = [primType p] ∧ t = primType q ∧ convertible p q
  | .test o p, ts, t => ts = [primType p,primType p] ∧ t = Tbool ∧ testable o p
  | .polyCompare, ts, t => ∃ a, ts = [a,a] ∧ t = Tint
  | .ffi _, ts, t => ts = [Tstring,Tword8array] ∧ t = Ttup []
  | .aw8subBit, ts, t => ts = [Tword8array,Tint] ∧ t = Tbool
  | .aw8updateBit, ts, t => ts = [Tword8array,Tint,Tbool] ∧ t = Ttup []
  | .copyStrAw8, ts, t => ts = [Tstring,Tint,Tint,Tword8array,Tint] ∧ t = Ttup []
  | .copyAw8Str, ts, t => ts = [Tword8array,Tint,Tint] ∧ t = Tstring
  | _, _, _ => False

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
  -- Opening a module extends the type environment, so it is not fixed here.
  inductive Typed : TypeEnv → Context → Expr → Ty → Prop where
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
    | mat : Typed g d e a → rows ≠ [] → TypedRows g d rows a t → Typed g d (.mat e rows) t
    | handle : Typed g d e t → rows ≠ [] → TypedRows g d rows Texn t → Typed g d (.handle e rows) t
    | typed : astFree [] a → astNames g.t a → Typed g d e (astType g.t a) →
        Typed g d (.typed e a) (astType g.t a)
    | located : Typed g d e t → Typed g d (.located e l) t
    | openE : openTypes path g = some o → Typed (extendTypes o g) (mask (hides o.v) d) e t →
        Typed g d (.openE path e) t
    | assert : Typed g d e t → typeShape (numTvs d) g s t → Typed g d (.assert e s) t
  inductive TypedRows : TypeEnv → Context → Rows → Ty → Ty → Prop where
    | nil : TypedRows g d [] a t
    | cons : (patNames p).Nodup → TypedPat (numTvs d) g p a bs →
        (∀ x, q = some x → Typed g (bindVars 0 bs d) x Tbool) → Typed g (bindVars 0 bs d) e t →
        TypedRows g d rows a t → TypedRows g d ((p,q,e) :: rows) a t
  inductive TypedFuns : TypeEnv → Context → Funs Expr → Bindings → Prop where
    | nil : TypedFuns g d [] []
    | cons : checkFree (numTvs d) [] (Tfn a b) →
        Typed g (.name x 0 a d) e b → TypedFuns g d fs bs → Lib.lookup bs f = none →
        TypedFuns g d ((f,x,e) :: fs) ((f,Tfn a b) :: bs)
  inductive TypedList : TypeEnv → Context → List Expr → List Ty → Prop where
    | nil : TypedList g d [] []
    | cons : Typed g d e t → TypedList g d es ts → TypedList g d (e :: es) (t :: ts)
end

/-- CakeML's judgment for a whole table of rows. Patterns are typed below n
    type binders, and the variables they bind are generalized over k. -/
def typePes (n k : Nat) (g : TypeEnv) (d : Context) (rows : Rows) (a t : Ty) : Prop :=
  ∀ row ∈ rows, ∃ bs, (patNames row.1).Nodup ∧ TypedPat n g row.1 a bs ∧
    (∀ x, row.2.1 = some x → Typed g (bindVars k bs d) x Tbool) ∧ Typed g (bindVars k bs d) row.2.2 t

theorem typedRowsIff {g d rows a t} : TypedRows g d rows a t ↔ typePes (numTvs d) 0 g d rows a t := by
  induction rows with
  | nil => exact ⟨fun _ => nofun,fun _ => .nil⟩
  | cons row rows ih =>
    constructor
    · intro h
      cases h with
      | cons nd p guard e rest => exact List.forall_mem_cons.mpr ⟨⟨_,nd,p,guard,e⟩,ih.mp rest⟩
    · intro h
      obtain ⟨⟨_,nd,p,guard,e⟩,rest⟩ := List.forall_mem_cons.mp h
      exact .cons nd p guard e (ih.mpr rest)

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
  | .typed e _ | .located e _ | .openE _ e => isValue e
  | _ => False

end Hol2Lean.CakeML.Ref
