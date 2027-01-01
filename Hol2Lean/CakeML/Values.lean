import Hol2Lean.CakeML.Namespace

namespace Hol2Lean.CakeML
open Candle (MLString)

abbrev Names := NS MLString MLString
abbrev Word64 := Cart Prop (Twice (Twice (Twice (Twice (Twice (Twice Unit))))))

inductive Literal where
  | int (i : Int) | char (c : UInt8) | str (s : MLString)
  | word8 (w : Byte) | word64 (w : Word64) | float64 (w : Word64)
  deriving Inhabited

def litCase (v : Literal) (i : Int → α) (c : UInt8 → α) (s : MLString → α)
    (b : Byte → α) (w d : Word64 → α) :=
  match v with
  | .int x => i x | .char x => c x | .str x => s x
  | .word8 x => b x | .word64 x => w x | .float64 x => d x

structure SemEnv (V : Type u) where
  -- Keep NS explicit for the nested recursor of Value.
  v : NS MLString MLString V
  c : Names (Nat × Stamp)
  deriving Inhabited

def semCase (e : SemEnv V) (f : Names V → Names (Nat × Stamp) → α) := f e.v e.c
def semSet (e : SemEnv V) := nsValues e.v

abbrev Funs (E : Type) := List (MLString × MLString × E)
abbrev Bindings := List (MLString × Ty)

inductive Value (E : Type) where
  | lit (v : Literal)
  | con (stamp : Option Stamp) (vs : List (Value E))
  | closure (env : SemEnv (Value E)) (n : MLString) (body : E)
  | recclosure (env : SemEnv (Value E)) (funs : Funs E) (n : MLString)
  | loc (equality : Prop) (addr : Nat)
  | vector (vs : List (Value E))
  | env (e : SemEnv (Value E)) (id : Nat × Nat)
  deriving Inhabited

def valueCase (v : Value E) (l : Literal → α) (c : Option Stamp → List (Value E) → α)
    (f : SemEnv (Value E) → MLString → E → α) (r : SemEnv (Value E) → Funs E → MLString → α)
    (a : Prop → Nat → α) (b : List (Value E) → α) (s : SemEnv (Value E) → Nat × Nat → α) :=
  match v with
  | .lit x => l x | .con k vs => c k vs | .closure e n x => f e n x
  | .recclosure e fs n => r e fs n | .loc t n => a t n | .vector vs => b vs | .env e i => s e i

inductive Context where
  | empty
  | tvar (n : Nat) (tail : Context)
  | name (x : MLString) (n : Nat) (t : Ty) (tail : Context)
  deriving Inhabited

def contextCase (c : Context) (a : α) (b : Nat → Context → α)
    (f : MLString → Nat → Ty → Context → α) :=
  match c with | .empty => a | .tvar n t => b n t | .name x n t l => f x n t l

def bindTvar (n : Nat) (l : Context) := if n = 0 then l else Context.tvar n l

def bindVars (n : Nat) : Bindings → Context → Context
  | [], l => l
  | (x,t) :: xs, l => .name x n t (bindVars n xs l)

def numTvs : Context → Nat
  | .empty => 0
  | .tvar n l => n + numTvs l
  | .name _ _ _ l => numTvs l

abbrev ValEnv := Names (Nat × Ty)
abbrev CtorEnv := Names SignatureEntry
abbrev AbbrevEnv := Names (List MLString × Ty)

structure TypeEnv where
  v : ValEnv
  c : CtorEnv
  t : AbbrevEnv
  deriving Inhabited

def typeEnvCase (e : TypeEnv) (f : ValEnv → CtorEnv → AbbrevEnv → α) := f e.v e.c e.t

def okAbbrev (e : NS A B (List MLString × Ty)) : Prop := nsAll (fun _ p => checkFree 0 p.1 p.2) e
def okCtors (e : NS A B (List MLString × List Ty × C)) : Prop := nsAll (fun _ p => ∀ t ∈ p.2.1, checkFree 0 p.1 t) e
def okVals (e : NS A B (Nat × Ty)) : Prop := nsAll (fun _ p => checkFree p.1 [] p.2) e
def okEnv (e : TypeEnv) : Prop := okVals e.v ∧ okCtors e.c ∧ okAbbrev e.t

def okContext : Context → Prop
  | .empty => True
  | .tvar _ l => okContext l
  | .name _ n t l => checkFree (n + numTvs l) [] t ∧ okContext l

def addContext : Context → NS A MLString (Nat × Ty) → NS A MLString (Nat × Ty)
  | .empty, e => e
  | .tvar _ l, e => addContext l e
  | .name x n t l, e => nsBind x (n,t) (addContext l e)

def typeCtor (c : Candle.FMap A (B × List C × D)) (_ : I) (p : Nat × A) (q : B × List C × D) : Prop :=
  Candle.Faithful.flookup c p.2 = some q ∧ q.2.1.length = p.1

/-- An arbitrary interpretation of the two judgments used by closure typing. -/
structure Static where
  Expr : Type
  inhabited : Nonempty Expr
  typeE : TypeEnv → Context → Expr → Ty → Prop
  typeFuns : TypeEnv → Context → Funs Expr → Bindings → Prop

instance (s : Static) : Nonempty s.Expr := s.inhabited

/-- Only the general value weakening theorem changes the binder count. -/
structure Expansion (S : Static) : Prop where
  expandE : ∀ Γ Δ x a e b n, okEnv Γ → okContext Δ → numTvs Δ = 0 →
    S.typeE Γ (.name x 0 a Δ) e b → S.typeE Γ (.name x 0 a (bindTvar n Δ)) e b
  expandFuns : ∀ Γ Δ bs fs n, okEnv Γ → okContext Δ → numTvs Δ = 0 →
    S.typeFuns Γ (bindVars 0 bs Δ) fs bs → S.typeFuns Γ (bindVars 0 bs (bindTvar n Δ)) fs bs

structure WithWeakening extends Static where
  expansion : Expansion toStatic

end Hol2Lean.CakeML
