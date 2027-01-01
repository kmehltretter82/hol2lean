import Hol2Lean.CakeML.Expressions

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

/-- Resolve names with decidable equality on byte strings. -/
def search (x : MLString) : List (MLString × A) → Option A
  | [] => none
  | (n,v)::xs => if n = x then some v else search x xs

def resolve : Names A → Name → Option A
  | .bind xs _, .short x => search x xs
  | .bind _ ms, .long m i => (search m ms).bind fun s => resolve s i

theorem searchEq (x : MLString) (xs : List (MLString × A)) : search x xs = Lib.lookup xs x := by
  induction xs <;> simp_all [search,Lib.lookup]

theorem resolveEq (e : Names A) (i : Name) : resolve e i = nsLookup e i := by
  induction i generalizing e <;> cases e <;> simp [resolve,nsLookup,searchEq]
  case long.bind m i ih _ ms => cases Lib.lookup ms m <;> first | rfl | exact ih _

/-- The contents of a module. -/
def enter : Names A → List MLString → Option (Names A)
  | e, [] => some e
  | .bind _ ms, m::path => (search m ms).bind fun e => enter e path

theorem enterEq (e : Names A) (path) : enter e path = nsLookupMod e path := by
  induction path generalizing e <;> cases e <;> simp [enter,nsLookupMod,searchEq]
  case cons.bind m path ih _ ms => cases Lib.lookup ms m <;> first | rfl | exact ih _

def openModule (path : List MLString) (e : Names A) : Option (Names A) :=
  if path = [] then none else enter e path

theorem openModuleEq (path) (e : Names A) : openModule path e = nsOpen path e := by
  simp only [openModule,nsOpen,Lib.cond,enterEq]
  congr

def writeRef (k : Nat) (v : V) (s : Memory V) :=
  match CakeML.lookup k s with
  | some (.ref _) => some (s.set k (.ref v))
  | _ => none

theorem writeRefEq (k : Nat) (v : V) (s : Memory V) :
    writeRef k v s = assign k (.ref v) s := by
  unfold writeRef assign
  cases CakeML.lookup k s <;> first | rfl | cases ‹Cell V› <;> simp [sameKind]

/-- Constructor applications check the arity before running the arguments. -/
def conCheck (e : Names (Nat × S)) : Option Name → Nat → Prop
  | none, _ => True
  | some k, n => match resolve e k with | none => False | some (m,_) => n = m

instance (e : Names (Nat × S)) (k n) : Decidable (conCheck e k n) := by
  unfold conCheck
  split <;> first | infer_instance | split <;> infer_instance

def buildConv (e : Names (Nat × Stamp)) (k : Option Name) (vs : List (Value E)) : Option (Value E) :=
  match k with
  | none => some (.con none vs)
  | some k => (resolve e k).map fun p => .con (some p.2) vs

def yes : Value E := .con (some (.typeStamp (Candle.lit "True") 0 1)) []
def no : Value E := .con (some (.typeStamp (Candle.lit "False") 0 0)) []

noncomputable def boolV (b : Prop) : Value E := Lib.cond b yes no

/-- HOL4 compares values with the two Boolean constructors. Inspecting the
    stamp gives the same answer without deciding equality of closures. -/
def asBool : Value E → Option Bool
  | .con (some (.typeStamp x 0 p)) [] =>
    if x = Candle.lit "True" ∧ p = 1 then some true
    else if x = Candle.lit "False" ∧ p = 0 then some false else none
  | _ => none

theorem asBoolYes : asBool (yes : Value E) = some true := by simp [yes,asBool]

theorem asBoolNo : asBool (no : Value E) = some false := by simp [no,asBool]

theorem asBoolEq (v : Value E) (b : Bool) : asBool v = some b ↔ v = if b then yes else no := by
  constructor
  · unfold asBool
    split
    · split
      · rename_i h
        rintro ⟨rfl⟩
        simp [yes,h.1,h.2]
      · split
        · rename_i h
          rintro ⟨rfl⟩
          simp [no,h.1,h.2]
        · nofun
    · nofun
  · rintro rfl
    cases b
    · exact asBoolNo
    · exact asBoolYes

/-- The Boolean that makes a connective evaluate its second operand. -/
def LogOp.more : LogOp → Bool → Bool
  | .both, b => b
  | .either, b => !b

inductive Branch (E V : Type) where
  | exp (e : E)
  | val (v : V)
  deriving Inhabited

def branchCase (b : Branch E V) (f : E → α) (g : V → α) :=
  match b with | .exp e => f e | .val v => g v

def doLog (op : LogOp) (v : Value E) (e : E) : Option (Branch E (Value E)) :=
  (asBool v).map fun b => if op.more b then .exp e else .val v

def doIf (v : Value E) (a b : A) : Option A := (asBool v).map fun t => if t then a else b

theorem doLogEq (op : LogOp) (v : Value E) (e : E) : doLog op v e =
    Lib.cond (op = .both ∧ v = boolV True ∨ op = .either ∧ v = boolV False) (some (.exp e))
      (Lib.cond (op = .both ∧ v = boolV False ∨ op = .either ∧ v = boolV True) (some (.val v)) none) := by
  have t := asBoolEq v true
  have f := asBoolEq v false
  simp only [ite_true,Bool.false_eq_true,ite_false] at t f
  simp only [doLog,boolV,Lib.cond,ite_true,ite_false,← t,← f]
  cases op <;> rcases asBool v with _|_|_ <;> simp [LogOp.more]

theorem doIfEq (v : Value E) (a b : A) : doIf v a b =
    Lib.cond (v = boolV True) (some a) (Lib.cond (v = boolV False) (some b) none) := by
  have t := asBoolEq v true
  have f := asBoolEq v false
  simp only [ite_true,Bool.false_eq_true,ite_false] at t f
  simp only [doIf,boolV,Lib.cond,ite_true,ite_false,← t,← f]
  rcases asBool v with _|_|_ <;> simp

end Hol2Lean.CakeML.Ref
