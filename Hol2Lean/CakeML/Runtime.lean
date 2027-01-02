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

def writeArray (k : Nat) (vs : List V) (s : Memory V) :=
  match CakeML.lookup k s with
  | some (.array _) => some (s.set k (.array vs))
  | _ => none

theorem writeArrayEq (k : Nat) (vs : List V) (s : Memory V) :
    writeArray k vs s = assign k (.array vs) s := by
  unfold writeArray assign
  cases CakeML.lookup k s <;> first | rfl | cases ‹Cell V› <;> simp [sameKind]

def writeBytes (k : Nat) (ws : List Byte) (s : Memory V) :=
  match CakeML.lookup k s with
  | some (.bytes _) => some (s.set k (.bytes ws))
  | _ => none

theorem writeBytesEq (k : Nat) (ws : List Byte) (s : Memory V) :
    writeBytes k ws s = assign k (.bytes ws) s := by
  unfold writeBytes assign
  cases CakeML.lookup k s <;> first | rfl | cases ‹Cell V› <;> simp [sameKind]

/-- Only a pending thunk can be overwritten. -/
def writeThunk (k : Nat) (m : ThunkMode) (v : V) (s : Memory V) :=
  match CakeML.lookup k s with
  | some (.thunk .pending _) => some (s.set k (.thunk m v))
  | _ => none

theorem writeThunkEq (k : Nat) (m : ThunkMode) (v : V) (s : Memory V) :
    writeThunk k m v s = assign k (.thunk m v) s := by
  unfold writeThunk assign
  cases CakeML.lookup k s <;> first | rfl | cases ‹Cell V› <;> first | (cases ‹ThunkMode› <;> simp [sameKind]) | simp [sameKind]

def absInt (i : Int) : Int := Int.ofNat i.natAbs

theorem absIntEq (i : Int) : absInt i = if i < 0 then -i else i := by
  cases i <;> simp [absInt] <;> omega

def strlen (s : MLString) : Nat := s.bytes.length
def strcat (a b : MLString) : MLString := .implode (a.bytes ++ b.bytes)

def splitP (p : A → Bool) : List A → List A × List A
  | [] => ([],[])
  | x::xs => if p x then ([],x::xs) else let r := splitP p xs; (x::r.1,r.2)

noncomputable def splitProp (p : A → Prop) : List A → List A × List A
  | [] => ([],[])
  | x::xs => Lib.cond (p x) ([],x::xs) (x :: (splitProp p xs).1, (splitProp p xs).2)

theorem splitPEq {p : A → Bool} {q : A → Prop} (h : ∀ x, p x = true ↔ q x) :
    ∀ xs, splitP p xs = splitProp q xs
  | [] => rfl
  | x::xs => by
    rw [splitP,splitProp]
    by_cases hx : q x
    · simp [Lib.cond,hx,(h x).mpr hx]
    · have nf : p x = false := by cases e : p x <;> first | rfl | exact absurd ((h x).mp e) hx
      simp [Lib.cond,hx,nf,splitPEq h xs]

def scanEq (start stop : Nat) (c : UInt8) (s : MLString) : Nat :=
  if stop ≤ start then stop
  else start + (splitP (· == c) ((s.bytes.take stop).drop start)).1.length

def scanNeq (start stop : Nat) (c : UInt8) (s : MLString) : Nat :=
  if stop ≤ start then stop
  else start + (splitP (· != c) ((s.bytes.take stop).drop start)).1.length

def copyArray (src : List A × Int) (len : Int) (dst : Option (List A × Int)) : Option (List A) :=
  if src.2 < 0 ∨ len < 0 ∨ src.1.length < (src.2 + len).natAbs then none
  else
    let copied := (src.1.drop src.2.natAbs).take len.natAbs
    match dst with
    | none => some copied
    | some (ds, dstoff) =>
      if dstoff < 0 ∨ ds.length < (dstoff + len).natAbs then none
      else some (ds.take dstoff.natAbs ++ copied ++ ds.drop (dstoff + len).natAbs)

def shiftSeq (k : Nat) (s : Nat → A) : Nat → A := fun i => s (i + k)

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
