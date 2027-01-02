import Hol2Lean.CakeML.Runtime

/- The pattern matcher. Matching can miss, fail with a type error, or extend
   the given bindings. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

/-- An unspecified value. Running it does not terminate. -/
partial def missing [Nonempty α] (_ : Unit) : α := missing ()

/-- HOL4 leaves THE unspecified at NONE. -/
def the [Nonempty α] : Option α → α
  | some x => x
  | none => missing ()

private instance (p : Prop) : Nonempty (Decidable p) := ⟨Classical.propDecidable p⟩

/-- Deciding a noncomputable proposition via an opaque placeholder. Proofs
    split on the underlying `Decidable` witness; executing it does not terminate. -/
def checkProp (p : Prop) : Bool := @decide p (missing ())

theorem checkPropIff (p : Prop) : checkProp p = true ↔ p := by
  unfold checkProp
  cases (missing () : Decidable p) <;> simp

@[simp] theorem checkPropTrue : checkProp True = true := (checkPropIff True).mpr trivial
@[simp] theorem checkPropFalse : checkProp False = false :=
  Bool.eq_false_iff.mpr fun h => (checkPropIff False).mp h

/-- Words are functions into Prop, so no program can compare them. Results
    about word patterns are proved, but running one does not terminate. -/
private def compareWords (a b : Cart Prop ι) : Bool := checkProp (a = b)

def litSame : Literal → Literal → Prop
  | .int _, .int _ | .char _, .char _ | .str _, .str _ => True
  | .word8 _, .word8 _ | .word64 _, .word64 _ | .float64 _, .float64 _ => True
  | _, _ => False

def litCompare : Literal → Literal → Option Bool
  | .int a, .int b => some (a = b)
  | .char a, .char b => some (a = b)
  | .str a, .str b => some (a = b)
  | .word8 a, .word8 b => some (compareWords a b)
  | .word64 a, .word64 b => some (compareWords a b)
  | .float64 a, .float64 b => some (compareWords a b)
  | _, _ => none

theorem litCompareEq (a b : Literal) : litCompare a b =
    Lib.cond (a = b) (some true) (Lib.cond (litSame a b) (some false) none) := by
  cases a <;> cases b <;> simp [litCompare,litSame,Lib.cond,compareWords]
  all_goals split <;> simp_all

deriving instance DecidableEq for Stamp

instance : ∀ a b, Decidable (sameType a b)
  | .typeStamp _ i _, .typeStamp _ j _ => inferInstanceAs (Decidable (i = j))
  | .exnStamp _, .exnStamp _ => isTrue trivial
  | .typeStamp .., .exnStamp _ | .exnStamp _, .typeStamp .. => isFalse id

inductive Match (A : Type u) where
  | miss | wrong
  | hit (x : A)
  deriving Inhabited

def matchCase (m : Match A) (a b : α) (f : A → α) :=
  match m with | .miss => a | .wrong => b | .hit x => f x

abbrev Binds (V : Type) := List (MLString × V)

def reorder [Nonempty V] (names : List MLString) (b : Binds V) : Binds V :=
  names.map fun x => (x,the (search x b))

mutual
  def pmatch (e : Names (Nat × Stamp)) (s : Memory (Value E)) :
      Pat → Value E → Binds (Value E) → Match (Binds (Value E))
    | .any, _, b => .hit b
    | .var x, v, b => .hit ((x,v)::b)
    | .lit l, .lit r, b =>
      match litCompare l r with
      | some true => .hit b
      | some false => .miss
      | none => .wrong
    | .con (some k) ps, .con (some tag) vs, b =>
      match resolve e k with
      | none => .wrong
      | some (n,own) =>
        if sameType own tag ∧ ps.length = n then
          if own = tag then if vs.length = n then pmatchList e s ps vs b else .wrong
          else .miss
        else .wrong
    | .con none ps, .con none vs, b => if ps.length = vs.length then pmatchList e s ps vs b else .wrong
    | .ref p, .loc _ n, b =>
      match CakeML.lookup n s with
      | some (.ref v) => pmatch e s p v b
      | _ => .wrong
    | .as p x, v, b => pmatch e s p v ((x,v)::b)
    | .or p q, v, b =>
      if (patNames p).Perm (patNames q) then
        match pmatch e s p v b, pmatch e s q v [] with
        | .wrong, _ | _, .wrong => .wrong
        | .hit c, _ => .hit c
        | .miss, .miss => .miss
        | .miss, .hit c => .hit (reorder (patNames p) c ++ b)
      else .wrong
    | .typed p _, v, b => pmatch e s p v b
    | _, _, _ => .wrong

  def pmatchList (e : Names (Nat × Stamp)) (s : Memory (Value E)) :
      List Pat → List (Value E) → Binds (Value E) → Match (Binds (Value E))
    | [], [], b => .hit b
    | p::ps, v::vs, b =>
      match pmatch e s p v b with
      | .wrong => .wrong
      | .hit c => pmatchList e s ps vs c
      -- A later type error takes precedence over an earlier miss.
      | .miss => match pmatchList e s ps vs b with | .wrong => .wrong | _ => .miss
    | _, _, _ => .wrong
end

def Match.sane : Match A → Bool
  | .wrong => false
  | _ => true

/-- Checked before the first row and again after a guard has run. -/
def canMatch (e : Names (Nat × Stamp)) (s : Memory (Value E)) (ps : List Pat) (v : Value E) : Prop :=
  ∀ p ∈ ps, (pmatch e s p v []).sane = true

instance (e : Names (Nat × Stamp)) (s : Memory (Value E)) (ps v) : Decidable (canMatch e s ps v) :=
  List.decidableBAll _ ps

def checkPrim : Prim → Value E → Prop
  | .bool, v => (asBool v).isSome
  | .int, .lit (.int _) | .char, .lit (.char _) | .str, .lit (.str _) => True
  | .word .w8, .lit (.word8 _) | .word .w64, .lit (.word64 _) | .float64, .lit (.float64 _) => True
  | _, _ => False

instance (p) (v : Value E) : Decidable (checkPrim p v) := by
  unfold checkPrim
  split <;> infer_instance

/-- The elements of a value built from CakeML's list constructors. -/
def toList : Value E → Option (List (Value E))
  | .con (some tag) [] => if tag = .typeStamp (Candle.lit "[]") 1 0 then some [] else none
  | .con (some tag) [v,w] =>
    if tag = .typeStamp (Candle.lit "::") 1 1 then (toList w).map (v :: ·) else none
  | _ => none

def arity (e : Names (Nat × Stamp)) (k : Name) : Nat := ((resolve e k).map Prod.fst).getD 0

mutual
  def shapeHolds (e : Names (Nat × Stamp)) : Shape → Value E → Bool
    | .any, _ => true
    | .prim p, v => decide (checkPrim p v)
    | .con k, v => (pmatch e [] (.con (some k) (List.replicate (arity e k) .any)) v []).sane
    | .tuple ss, v => match v with | .con none vs => shapesHold e ss vs | _ => false
    | .list s, v => match toList v with | none => false | some vs => vs.all (shapeHolds e s)
  def shapesHold (e : Names (Nat × Stamp)) : List Shape → List (Value E) → Bool
    | [], [] => true
    | s::ss, v::vs => shapeHolds e s v && shapesHold e ss vs
    | _, _ => false
end

/-- A failed assertion is a type error. -/
def checkShape (e : Names (Nat × Stamp)) (s : Shape) (v : Value E) : Prop := shapeHolds e s v = true
def checkShapes (e : Names (Nat × Stamp)) (ss : List Shape) (vs : List (Value E)) : Prop := shapesHold e ss vs = true

instance (e : Names (Nat × Stamp)) (s) (v : Value E) : Decidable (checkShape e s v) :=
  inferInstanceAs (Decidable (_ = true))

/-- The Subscript exception value raised by out-of-bounds operations. -/
def subscriptExn : Value E := .con (some (.exnStamp 3)) []

def listToV : List (Value E) → Value E
  | [] => .con (some (.typeStamp (Candle.lit "[]") 1 0)) []
  | v::vs => .con (some (.typeStamp (Candle.lit "::") 1 1)) [v, listToV vs]

def toCharList : Value E → Option (List UInt8)
  | .con (some tag) [] => if tag = .typeStamp (Candle.lit "[]") 1 0 then some [] else none
  | .con (some tag) [.lit (.char c), v] =>
    if tag = .typeStamp (Candle.lit "::") 1 1 then (toCharList v).map (c :: ·) else none
  | _ => none

def vsToString : List (Value E) → Option MLString
  | [] => some (Candle.lit "")
  | .lit (.str s) :: vs => (vsToString vs).map (strcat s)
  | _ :: _ => none

def ctorSameType : Option Stamp → Option Stamp → Prop
  | none, none => True
  | some a, some b => sameType a b
  | _, _ => False

instance : ∀ a b, Decidable (ctorSameType a b)
  | none, none => isTrue trivial
  | some a, some b => inferInstanceAs (Decidable (sameType a b))
  | none, some _ | some _, none => isFalse id

inductive EqResult where
  | val (b : Prop)
  | typeError
  deriving Inhabited

def eqResultCase (r : EqResult) (f : Prop → α) (err : α) : α :=
  match r with | .val b => f b | .typeError => err

mutual
  noncomputable def doEq : Value E → Value E → EqResult
    | .lit l1, .lit l2 => Lib.cond (litSame l1 l2) (.val (l1 = l2)) .typeError
    | .loc b1 l1, .loc b2 l2 => Lib.cond (b1 ∧ b2) (.val (l1 = l2)) .typeError
    | .con c1 vs1, .con c2 vs2 =>
      Lib.cond (c1 = c2 ∧ vs1.length = vs2.length) (doEqList vs1 vs2)
        (Lib.cond (ctorSameType c1 c2) (.val False) .typeError)
    | .vector vs1, .vector vs2 =>
      Lib.cond (vs1.length = vs2.length) (doEqList vs1 vs2) (.val False)
    | .closure .., .closure .. | .closure .., .recclosure ..
    | .recclosure .., .closure .. | .recclosure .., .recclosure .. => .val True
    | .env _ (g1,i1), .env _ (g2,i2) => .val (g1 = g2 ∧ i1 = i2)
    | _, _ => .typeError

  noncomputable def doEqList : List (Value E) → List (Value E) → EqResult
    | [], [] => .val True
    | v1::vs1, v2::vs2 =>
      match doEq v1 v2 with
      | .val r => Lib.cond (¬r) (.val False) (doEqList vs1 vs2)
      | .typeError => .typeError
    | _, _ => .val False
end

mutual
  def checkEq : Value E → Value E → Option Bool
    | .lit l1, .lit l2 => litCompare l1 l2
    | .loc b1 l1, .loc b2 l2 => if checkProp (b1 ∧ b2) then some (l1 == l2) else none
    | .con c1 vs1, .con c2 vs2 =>
      if c1 = c2 ∧ vs1.length = vs2.length then checkEqList vs1 vs2
      else if ctorSameType c1 c2 then some false
      else none
    | .vector vs1, .vector vs2 =>
      if vs1.length = vs2.length then checkEqList vs1 vs2 else some false
    | .closure .., .closure .. | .closure .., .recclosure ..
    | .recclosure .., .closure .. | .recclosure .., .recclosure .. => some true
    | .env _ (g1,i1), .env _ (g2,i2) => some (g1 == g2 && i1 == i2)
    | _, _ => none

  def checkEqList : List (Value E) → List (Value E) → Option Bool
    | [], [] => some true
    | v1::vs1, v2::vs2 =>
      match checkEq v1 v2 with
      | none => none
      | some false => some false
      | some true => checkEqList vs1 vs2
    | _, _ => some false
end

def ofOptBool : Option Bool → EqResult
  | none => .typeError
  | some b => .val (b = true)

mutual
  theorem checkEqSpec : ∀ v1 v2 : Value E, ofOptBool (checkEq v1 v2) = doEq v1 v2
    | .lit l1, .lit l2 => by
      rw [checkEq,doEq,litCompareEq]
      by_cases h : l1 = l2
      · subst h
        have same : litSame l1 l1 := by cases l1 <;> trivial
        simp [Lib.cond,same,ofOptBool]
      · by_cases same : litSame l1 l2 <;> simp [Lib.cond,h,same,ofOptBool]
    | .loc b1 l1, .loc b2 l2 => by
      rw [checkEq,doEq]
      by_cases h : b1 ∧ b2 <;> simp [Lib.cond,h,ofOptBool]
    | .con c1 vs1, .con c2 vs2 => by
      rw [checkEq,doEq]
      by_cases h : c1 = c2 ∧ vs1.length = vs2.length
      · simp only [h,Lib.cond]
        exact checkEqListSpec vs1 vs2
      · by_cases same : ctorSameType c1 c2 <;> simp [h,same,Lib.cond,ofOptBool]
    | .vector vs1, .vector vs2 => by
      rw [checkEq,doEq]
      by_cases h : vs1.length = vs2.length
      · simp only [h,Lib.cond]
        exact checkEqListSpec vs1 vs2
      · simp [h,Lib.cond,ofOptBool]
    | .closure .., .closure .. | .closure .., .recclosure ..
    | .recclosure .., .closure .. | .recclosure .., .recclosure .. => by
      simp [checkEq,doEq,ofOptBool]
    | .env _ (g1,i1), .env _ (g2,i2) => by
      simp [checkEq,doEq,ofOptBool]
    | .lit _, .con .. | .lit _, .closure .. | .lit _, .recclosure .. | .lit _, .loc .. | .lit _, .vector _ | .lit _, .env ..
    | .con .., .lit _ | .con .., .closure .. | .con .., .recclosure .. | .con .., .loc .. | .con .., .vector _ | .con .., .env ..
    | .closure .., .lit _ | .closure .., .con .. | .closure .., .loc .. | .closure .., .vector _ | .closure .., .env ..
    | .recclosure .., .lit _ | .recclosure .., .con .. | .recclosure .., .loc .. | .recclosure .., .vector _ | .recclosure .., .env ..
    | .loc .., .lit _ | .loc .., .con .. | .loc .., .closure .. | .loc .., .recclosure .. | .loc .., .vector _ | .loc .., .env ..
    | .vector _, .lit _ | .vector _, .con .. | .vector _, .closure .. | .vector _, .recclosure .. | .vector _, .loc .. | .vector _, .env ..
    | .env .., .lit _ | .env .., .con .. | .env .., .closure .. | .env .., .recclosure .. | .env .., .loc .. | .env .., .vector _ =>
      rfl

  theorem checkEqListSpec : ∀ vs1 vs2 : List (Value E), ofOptBool (checkEqList vs1 vs2) = doEqList vs1 vs2
    | [], [] => by simp [checkEqList,doEqList,ofOptBool]
    | v1::vs1, v2::vs2 => by
      rw [checkEqList,doEqList,← checkEqSpec v1 v2]
      cases checkEq v1 v2 with
      | none => rfl
      | some b =>
        cases b
        · simp [ofOptBool,Lib.cond]
        · simpa [ofOptBool,Lib.cond] using checkEqListSpec vs1 vs2
    | [], _::_ | _::_, [] => by simp [checkEqList,doEqList,ofOptBool]
end

end Hol2Lean.CakeML.Ref
