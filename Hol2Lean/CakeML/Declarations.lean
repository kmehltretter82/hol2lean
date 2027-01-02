import Hol2Lean.CakeML.Primitives

/- The syntax of declarations, and the part of the state that only `Eval`
   and `Denv` use. Both mention declarations, so they come before the
   evaluator. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

abbrev Val := Value Expr
abbrev Env := SemEnv Val

/-- Type parameters, type name and constructors of one datatype. -/
abbrev TypeDef := List MLString × MLString × List (MLString × List AstTy)

inductive Dec where
  | letD (l : Locs) (p : Pat) (e : Expr)
  | letrecD (l : Locs) (fs : Funs Expr)
  | typeD (l : Locs) (ts : List TypeDef)
  | abbrevD (l : Locs) (names : List MLString) (name : MLString) (t : AstTy)
  | exnD (l : Locs) (name : MLString) (ts : List AstTy)
  | modD (name : MLString) (ds : List Dec)
  -- The second list is visible outside, the first one only in the second.
  | localD (inner outer : List Dec)
  -- Binds the current environment to a variable.
  | envD (name : MLString)
  | openD (l : Locs) (path : List MLString)

instance : Inhabited Dec := ⟨.envD default⟩

/-- An environment number and the declarations evaluated in it. -/
abbrev EvalCall := (Nat × Nat) × Val

/-- HOL4's state of `Eval`. Its truth values are Booleans here, so that the
    evaluator can run. -/
structure EvalState where
  decode : Val → Option (List Dec)
  /-- Current generation, next number in it and next generation. -/
  counter : Nat × Nat × Nat
  initOK : Val → Val → Bool
  initialised : Bool
  closure : Val
  history : List EvalCall

instance : Inhabited EvalState := ⟨⟨fun _ => none,(0,0,0),fun _ _ => false,false,default,[]⟩⟩

/-- Decides whether a call of `Eval` succeeds (`none`) or fails with a message,
    and how many answers about pointer equality a failing call uses up. -/
abbrev EvalOracle := Bool × List EvalCall × EvalCall →
  Option MLString × (Val → Memory Val → (Nat → Nat → Bool) → Nat)

/-- Put an environment into a value with a fresh number. -/
def declareEnv (es : Option EvalState) (env : Env) : Option (Val × Option EvalState) :=
  es.map fun s => match s.counter with
    | (gen,id,next) => (.env env (gen,id),some {s with counter := (gen,id + 1,next)})

def buildCtors {A : Type _} (stamp : Nat) (cs : List (MLString × List A)) : List (MLString × Nat × Stamp) :=
  cs.mapIdx fun pos c => (c.1,c.2.length,.typeStamp c.1 stamp pos)

/-- The constructors of a group of datatypes, numbered from `stamp`. -/
def buildTypes : Nat → List TypeDef → Names (Nat × Stamp)
  | _, [] => fromList []
  | stamp, (_,_,cs)::ts => nsAppend (buildTypes (stamp + 1) ts) (fromList (buildCtors stamp cs).reverse)

private theorem bodySize [SizeOf A] [SizeOf B] (f : A × B × Expr) : sizeOf f.2.2 < sizeOf f := by
  rcases f with ⟨_,_,_⟩
  simp
  omega

private theorem guardSize {row : Pat × Option Expr × Expr} {a} (h : row.2.1 = some a) : sizeOf a < sizeOf row := by
  rcases row with ⟨_,_,_⟩
  subst h
  simp
  omega

/-- Every constructor application has the right number of arguments. This
    also covers function bodies, each in the scope of its local opens. -/
def ctorsHold (e : Names (Nat × Stamp)) : Expr → Bool
  | .lit _ | .var _ => true
  | .raise a | .fn _ a | .typed a _ | .located a _ | .assert a _ => ctorsHold e a
  | .con k es => decide (conCheck e k es.length) && es.all (ctorsHold e)
  | .app _ es => es.all (ctorsHold e)
  | .log _ a b | .letE _ a b => ctorsHold e a && ctorsHold e b
  | .ifE a b c => ctorsHold e a && ctorsHold e b && ctorsHold e c
  | .letrec fs a => fs.all (fun f => ctorsHold e f.2.2) && ctorsHold e a
  | .mat a rows | .handle a rows =>
    ctorsHold e a && rows.all fun row =>
      (match _h : row.2.1 with | none => true | some guard => ctorsHold e guard) && ctorsHold e row.2.2
  | .openE path a =>
    match openModule path e with
    | none => false
    | some o => ctorsHold (nsAppend o e) a
termination_by a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have lt := List.sizeOf_lt_of_mem ‹_ ∈ _›
      first
      | omega
      | have part := bodySize ‹_ × _ × Expr›
        omega
      | have part := guardSize ‹_ = some _›
        omega

def checkCtors (e : Names (Nat × Stamp)) (a : Expr) : Prop := ctorsHold e a = true

instance (e : Names (Nat × Stamp)) (a) : Decidable (checkCtors e a) := inferInstanceAs (Decidable (_ = true))

end Hol2Lean.CakeML.Ref
