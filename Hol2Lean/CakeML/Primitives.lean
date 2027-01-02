import Hol2Lean.CakeML.Words

/- Arithmetic, comparisons and conversions on primitive values. Integers,
   characters and strings can be run. Operations that inspect the bits of a
   word, and all floating-point operations, do not terminate when run. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Candle.Faithful (nameLt)

inductive FloatRounding where
  | nearest | up | down | zero
  deriving Inhabited

/-- HOL4's IEEE 754 operations on 64-bit patterns. -/
structure FloatOps where
  isNaN : Word64 → Prop
  equal : Word64 → Word64 → Prop
  lt : Word64 → Word64 → Prop
  le : Word64 → Word64 → Prop
  gt : Word64 → Word64 → Prop
  ge : Word64 → Word64 → Prop
  abs : Word64 → Word64
  neg : Word64 → Word64
  sqrt : FloatRounding → Word64 → Word64
  add : FloatRounding → Word64 → Word64 → Word64
  sub : FloatRounding → Word64 → Word64 → Word64
  mul : FloatRounding → Word64 → Word64 → Word64
  div : FloatRounding → Word64 → Word64 → Word64
  mulAdd : FloatRounding → Word64 → Word64 → Word64 → Word64
  deriving Inhabited

/-- One unspecified choice of all operations. No IEEE law about them is
    stated or used, so the results hold whatever they compute. -/
def floats : FloatOps := missing ()

/-- Replace every NaN by the pattern of all ones. -/
def fixNaN (w : Word64) : Word64 := if checkProp (floats.isNaN w) then Words.negate (Words.ofNat 1) else w

def floatOrder : Order → Word64 → Word64 → Prop
  | .lt => floats.lt | .gt => floats.gt | .le => floats.le | .ge => floats.ge

def natOrder : Order → Nat → Nat → Prop
  | .lt, a, b => a < b | .gt, a, b => a > b | .le, a, b => a ≤ b | .ge, a, b => a ≥ b

def intOrder : Order → Int → Int → Prop
  | .lt, a, b => a < b | .gt, a, b => a > b | .le, a, b => a ≤ b | .ge, a, b => a ≥ b

instance (o a b) : Decidable (natOrder o a b) := by cases o <;> (unfold natOrder; infer_instance)
instance (o a b) : Decidable (intOrder o a b) := by cases o <;> (unfold intOrder; infer_instance)

def decStringLt : ∀ a b, Decidable (Lib.stringLt a b)
  | [], [] | _::_, [] => isFalse id
  | [], _::_ => isTrue trivial
  | a::s, b::t =>
    have := decStringLt s t
    inferInstanceAs (Decidable (a.toNat < b.toNat ∨ (a = b ∧ Lib.stringLt s t)))

instance (a b : MLString) : Decidable (nameLt a b) := decStringLt a.bytes b.bytes

def nameLe (a b : MLString) : Prop := a = b ∨ nameLt a b
def nameGt (a b : MLString) : Prop := nameLt b a
def nameGe (a b : MLString) : Prop := nameLe b a

-- Shorter strings come first in the alternative order.
def fastLt (a b : MLString) : Prop := if strlen a = strlen b then nameLt a b else strlen a < strlen b
def fastLe (a b : MLString) : Prop := if strlen a = strlen b then nameLe a b else strlen a ≤ strlen b
def fastGt (a b : MLString) : Prop := if strlen a = strlen b then nameGt a b else strlen a > strlen b
def fastGe (a b : MLString) : Prop := if strlen a = strlen b then nameGe a b else strlen a ≥ strlen b

def nameOrder : Order → MLString → MLString → Prop
  | .lt => nameLt | .gt => nameGt | .le => nameLe | .ge => nameGe
def fastOrder : Order → MLString → MLString → Prop
  | .lt => fastLt | .gt => fastGt | .le => fastLe | .ge => fastGe

instance (a b) : Decidable (nameLe a b) := inferInstanceAs (Decidable (_ ∨ _))
instance (o a b) : Decidable (nameOrder o a b) := by
  cases o <;> (simp only [nameOrder,nameGt,nameGe]; infer_instance)
instance (o a b) : Decidable (fastOrder o a b) := by
  cases o <;> (simp only [fastOrder,fastLt,fastGt,fastLe,fastGe,nameGt,nameGe]; infer_instance)

/-- The Chr exception, raised for an integer that is not a character. -/
def chrExn : Value E := .con (some (.exnStamp 1)) []
/-- The Div exception, raised for a zero divisor. -/
def divExn : Value E := .con (some (.exnStamp 2)) []

def getLit : Value E → Option Literal
  | .lit l => some l
  | _ => none

-- HOL4 leaves these unspecified for other values.
def theInt : Value E → Int | .lit (.int i) => i | _ => missing ()
def theChar : Value E → UInt8 | .lit (.char c) => c | _ => missing ()
def theWord8 : Value E → Byte | .lit (.word8 w) => w | _ => missing ()
def theWord64 : Value E → Word64 | .lit (.word64 w) => w | _ => missing ()
def theFloat : Value E → Word64 | .lit (.float64 w) => w | _ => missing ()

section
open Words

def shiftWord {ι} [Nonempty ι] : Shift → Word ι → Nat → Word ι
  | .left => shiftLeft | .right => shiftRight | .signed => shiftSigned | .rotate => Words.rotate

def wordArith {ι} [Nonempty ι] : Arith → Word ι → Word ι → Option (Word ι)
  | .add, a, b => some (add a b)
  | .sub, a, b => some (subtract a b)
  | .and, a, b => some (both a b)
  | .or, a, b => some (either a b)
  | .xor, a, b => some (differ a b)
  | .shift s, a, b => some (shiftWord s a (toNat b))
  | _, _, _ => none

/-- A missing inner result stands for a division by zero. -/
def intArith : Arith → Int → Int → Option (Option Int)
  | .add, a, b => some (some (a + b))
  | .sub, a, b => some (some (a - b))
  | .mul, a, b => some (some (a * b))
  | .div .down, a, b => some (if b = 0 then none else some (a.fdiv b))
  | .mod .down, a, b => some (if b = 0 then none else some (a.fmod b))
  | .div .towardZero, a, b => some (if b = 0 then none else some (a.tdiv b))
  | .mod .towardZero, a, b => some (if b = 0 then none else some (a.tmod b))
  | .and, a, b => some (some (intAnd a b))
  | .or, a, b => some (some (intOr a b))
  | .xor, a, b => some (some (intXor a b))
  | .shift .left, a, b => some (some (intShift a b))
  | _, _, _ => none

def floatArith : Arith → List Word64 → Option Word64
  | .abs, [a] => some (floats.abs a)
  | .neg, [a] => some (floats.neg a)
  | .sqrt, [a] => some (fixNaN (floats.sqrt .nearest a))
  | .add, [a,b] => some (fixNaN (floats.add .nearest a b))
  | .sub, [a,b] => some (fixNaN (floats.sub .nearest a b))
  | .mul, [a,b] => some (fixNaN (floats.mul .nearest a b))
  | .div _, [a,b] => some (fixNaN (floats.div .nearest a b))
  | .fma, [a,b,c] => some (fixNaN (floats.mulAdd .nearest b c a))
  | _, _ => none

/-- The left summand is a raised exception. -/
def doArith (o : Arith) : Prim → List (Value E) → Option (Value E ⊕ Value E)
  | .float64, vs => (floatArith o (vs.map theFloat)).map fun w => .inr (.lit (.float64 w))
  | .int, [a,b] => (intArith o (theInt a) (theInt b)).map fun
    | none => .inl divExn
    | some i => .inr (.lit (.int i))
  | .word .w8, [a,b] => (wordArith o (theWord8 a) (theWord8 b)).map fun w => .inr (.lit (.word8 w))
  | .word .w64, [a,b] => (wordArith o (theWord64 a) (theWord64 b)).map fun w => .inr (.lit (.word64 w))
  | .bool, [a] => match o with
    | .not => some (.inr (if asBool a = some true then no else yes))
    | _ => none
  | _, _ => none

def doConvert (v : Value E) : Prim → Prim → Option (Value E ⊕ Value E)
  | .word .w8, .int => some (.inr (.lit (.int (Int.ofNat (toNat (theWord8 v))))))
  | .word .w64, .int => some (.inr (.lit (.int (Int.ofNat (toNat (theWord64 v))))))
  | .int, .word .w8 => some (.inr (.lit (.word8 (ofInt (theInt v)))))
  | .int, .word .w64 => some (.inr (.lit (.word64 (ofInt (theInt v)))))
  | .char, .int => some (.inr (.lit (.int (Int.ofNat (theChar v).toNat))))
  | .int, .char =>
    if theInt v < 0 ∨ theInt v > 255 then some (.inl chrExn)
    else some (.inr (.lit (.char (.ofNat (theInt v).natAbs))))
  | .char, .word .w8 => some (.inr (.lit (.word8 (charToWord (theChar v)))))
  | .word .w8, .char => some (.inr (.lit (.char (wordToChar (theWord8 v)))))
  | .float64, .word .w64 => some (.inr (.lit (.word64 (theFloat v))))
  | .word .w64, .float64 => some (.inr (.lit (.float64 (theWord64 v))))
  | _, _ => none

def testLit (o : Order) : Prim → Literal → Literal → Option Bool
  | .int, .int a, .int b => some (decide (intOrder o a b))
  | .char, .char a, .char b => some (decide (natOrder o a.toNat b.toNat))
  | .word .w8, .word8 a, .word8 b => some (decide (natOrder o (toNat a) (toNat b)))
  | .float64, .float64 a, .float64 b => some (checkProp (floatOrder o a b))
  | .str, .str a, .str b => some (decide (nameOrder o a b))
  | _, _, _ => none

def checkTest : Test → Prim → Value E → Value E → Option Bool
  | .equal, p, a, b =>
    if checkPrim p a ∧ checkPrim p b then
      if p = .float64 then some (checkProp (floats.equal (theFloat a) (theFloat b))) else checkEq a b
    else none
  | .compare o, p, .lit a, .lit b => testLit o p a b
  | .altCompare o, .str, .lit (.str a), .lit (.str b) => some (decide (fastOrder o a b))
  | _, _, _, _ => none

def doTest (o : Test) (p : Prim) (a b : Value E) : EqResult := ofOptBool (checkTest o p a b)
end

inductive CmpResult where
  | val (i : Int)
  | typeError
  deriving Inhabited

def cmpResultCase (r : CmpResult) (f : Int → α) (err : α) : α :=
  match r with | .val i => f i | .typeError => err

def compareInt (a b : Int) : Int := if a < b then -1 else if b < a then 1 else 0

def compareLit : Literal → Literal → CmpResult
  | .int a, .int b => .val (compareInt a b)
  | .char a, .char b => .val (compareInt (Int.ofNat a.toNat) (Int.ofNat b.toNat))
  | .str a, .str b => .val (if nameLt a b then -1 else if nameLt b a then 1 else 0)
  | .word8 a, .word8 b => .val (compareInt (Int.ofNat (Words.toNat a)) (Int.ofNat (Words.toNat b)))
  | .word64 a, .word64 b | .float64 a, .float64 b =>
    .val (compareInt (Int.ofNat (Words.toNat a)) (Int.ofNat (Words.toNat b)))
  | _, _ => .typeError

def compareStamp : Option Stamp → Option Stamp → CmpResult
  | some (.typeStamp x i p), some (.typeStamp y j q) =>
    if i ≠ j then .typeError
    else .val (if p = q ∧ x ≠ y then 1 else compareInt (Int.ofNat p) (Int.ofNat q))
  | some (.exnStamp i), some (.exnStamp j) => .val (if i = j then 0 else 1)
  | none, none => .val 0
  | _, _ => .typeError

mutual
  /-- Structural comparison. Locations do not reveal their order, and all
      functions compare equal. -/
  def compareVal : Value E → Value E → CmpResult
    | .lit a, .lit b => compareLit a b
    | .loc b i, .loc c j => if checkProp (b ∧ c) then .val (if i = j then 0 else 1) else .typeError
    | .con k vs, .con l ws =>
      if ¬ctorSameType k l then .typeError
      else if k = l then
        if vs.length = ws.length then compareVals vs ws
        else .val (compareInt (Int.ofNat vs.length) (Int.ofNat ws.length))
      else if ctorSameType k (some (.exnStamp 0)) then .val 1
      else if vs.isEmpty ∧ ¬ws.isEmpty then .val (-1)
      else if ¬vs.isEmpty ∧ ws.isEmpty then .val 1
      else compareStamp k l
    | .vector vs, .vector ws =>
      if vs.length = ws.length then compareVals vs ws
      else .val (compareInt (Int.ofNat vs.length) (Int.ofNat ws.length))
    | .closure .., .closure .. | .closure .., .recclosure ..
    | .recclosure .., .closure .. | .recclosure .., .recclosure .. => .val 0
    | .env _ (g,i), .env _ (h,j) =>
      .val (if g = h then compareInt (Int.ofNat i) (Int.ofNat j) else compareInt (Int.ofNat g) (Int.ofNat h))
    | _, _ => .typeError

  def compareVals : List (Value E) → List (Value E) → CmpResult
    | [], [] => .val 0
    | [], _::_ => .val (-1)
    | _::_, [] => .val 1
    | v::vs, w::ws =>
      match compareVal v w with
      | .val i => if i = 0 then compareVals vs ws else .val i
      | .typeError => .typeError
end

end Hol2Lean.CakeML.Ref
