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

/-- Words are functions into Prop, so no program can compare them. Results
    about word patterns are proved, but running one does not terminate. -/
private def compareWords (a b : Cart Prop ι) : Bool := @decide (a = b) (missing ())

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

end Hol2Lean.CakeML.Ref
