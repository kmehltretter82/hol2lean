import Init

/- The fragment of Candle's standard kernel executed by REFL. See the pinned
   holSyntaxScript.sml, holKernelScript.sml and ml_monadBaseScript.sml in
   experiments/candle. HOL strings are lists of bytes, including names. -/
namespace Hol2Lean.Candle

structure MLString where
  implode ::
  bytes : List UInt8
  deriving Inhabited, DecidableEq

def lit (s : String) : MLString := .implode s.toUTF8.data.toList

inductive HolType where
  | tyvar (name : MLString)
  | tyapp (op : MLString) (args : List HolType)
  deriving Inhabited

def funTy (a b : HolType) : HolType := .tyapp (lit "fun") [a, b]
def boolTy : HolType := .tyapp (lit "bool") []

def codomain : HolType → HolType
  | .tyapp _ (_ :: b :: _) => b
  | a => a

inductive Term where
  | var (name : MLString) (ty : HolType)
  | const (name : MLString) (ty : HolType)
  | comb (f x : Term)
  | abs (v body : Term)
  deriving Inhabited

def typeof : Term → HolType
  | .var _ a | .const _ a => a
  | .comb f _ => codomain (typeof f)
  | .abs v t => funTy (typeof v) (typeof t)

def equal (ty : HolType) : Term := .const (lit "=") (funTy ty (funTy ty boolTy))
def equation (x y : Term) : Term := .comb (.comb (equal (typeof x)) x) y

inductive Thm where
  | sequent (hyps : List Term) (concl : Term)
  deriving Inhabited

inductive Update where
  | constSpec (witnesses : List (MLString × Term)) (prop : Term)
  | typeDefn (name : MLString) (pred : Term) (abs rep : MLString)
  | newType (name : MLString) (arity : Nat)
  | newConst (name : MLString) (ty : HolType)
  | newAxiom (prop : Term)
  deriving Inhabited

abbrev Context := List Update

structure Refs where
  typeConstants : List (MLString × Nat)
  termConstants : List (MLString × HolType)
  axioms : List Thm
  context : Context
  oracle : Nat → Prop
  deriving Inhabited

inductive HolExn where
  | failure (msg : MLString)
  | clash (t : Term)
  deriving Inhabited

inductive Exc (α : Type u) (ε : Type v) where
  | success (x : α)
  | failure (e : ε)
  deriving Inhabited

abbrev M (σ : Type u) (α : Type v) (ε : Type w) := σ → Exc α ε × σ

def stExReturn (x : α) : M σ α ε := fun s => (.success x, s)

def stExBind (x : M σ α ε) (f : α → M σ β ε) : M σ β ε :=
  fun s => match x s with
    | (.success y, t) => f y t
    | (.failure e, t) => (.failure e, t)

def failWith (s : String) : M Refs α HolExn :=
  fun r => (.failure (.failure (lit s)), r)

def resultTy : HolType → M Refs HolType HolExn
  | .tyvar _ => failWith "dest_type: type variable not a constructor"
  | .tyapp _ (_ :: b :: _) => stExReturn b
  | .tyapp _ _ => failWith "match"

/-- The kernel's partial type inspection, including its failure paths. -/
def typeOf : Term → M Refs HolType HolExn
  | .var _ a | .const _ a => stExReturn a
  | .comb f _ => stExBind (typeOf f) resultTy
  | .abs (.var _ a) t => stExBind (typeOf t) (fun b => stExReturn (funTy a b))
  | .abs _ _ => failWith "match"

def safeMkEq (x y : Term) : M Refs Term HolExn :=
  stExBind (typeOf x) fun a => stExReturn (.comb (.comb (equal a) x) y)

def REFL (t : Term) : M Refs Thm HolExn :=
  stExBind (safeMkEq t t) fun eq => stExReturn (.sequent [] eq)

end Hol2Lean.Candle
