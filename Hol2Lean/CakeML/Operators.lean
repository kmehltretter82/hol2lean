import Hol2Lean.CakeML.Shapes

/- CakeML's primitive operators on numbers, words, characters and strings,
   with the operand types that the type system accepts. -/
namespace Hol2Lean.CakeML.Ref

inductive Shift where
  | left | right | signed | rotate
  deriving Inhabited, DecidableEq

inductive Rounding where
  | towardZero | down
  deriving Inhabited, DecidableEq

inductive Arith where
  | add | sub | mul | div (r : Rounding) | mod (r : Rounding)
  | neg | and | xor | or | not | abs | sqrt | fma | shift (s : Shift)
  deriving Inhabited, DecidableEq

inductive Order where
  | lt | gt | le | ge
  deriving Inhabited, DecidableEq

inductive Test where
  | equal | compare (o : Order) | altCompare (o : Order)
  deriving Inhabited, DecidableEq

-- Thunks delay a computation. Forcing one runs it and keeps the value.
inductive ThunkOp where
  | alloc (m : ThunkMode) | update (m : ThunkMode) | force
  deriving Inhabited, DecidableEq

def shiftCase (s : Shift) (a b c d : α) : α :=
  match s with | .left => a | .right => b | .signed => c | .rotate => d
def roundingCase (r : Rounding) (a b : α) : α := match r with | .towardZero => a | .down => b
def orderCase (o : Order) (a b c d : α) : α :=
  match o with | .lt => a | .gt => b | .le => c | .ge => d
def arithCase (o : Arith) (add sub mul : α) (div mod : Rounding → α) (neg and xor or not abs sqrt fma : α)
    (shift : Shift → α) : α :=
  match o with
  | .add => add | .sub => sub | .mul => mul | .div r => div r | .mod r => mod r
  | .neg => neg | .and => and | .xor => xor | .or => or | .not => not | .abs => abs
  | .sqrt => sqrt | .fma => fma | .shift s => shift s
def sizeCase (n : WordSize) (a b : α) : α := match n with | .w8 => a | .w64 => b
def primCase (p : Prim) (b i c s : α) (w : WordSize → α) (d : α) : α :=
  match p with
  | .bool => b | .int => i | .char => c | .str => s | .word n => w n | .float64 => d

/-- The number of operands, if the operator exists at this type. -/
def arity? : Arith → Prim → Option Nat
  | .add, .int | .sub, .int | .mul, .int | .div _, .int | .mod _, .int => some 2
  | .abs, .float64 | .neg, .float64 | .sqrt, .float64 => some 1
  | .add, .float64 | .sub, .float64 | .mul, .float64 | .div _, .float64 => some 2
  | .fma, .float64 => some 3
  | .add, .word _ | .sub, .word _ | .and, .word _ | .or, .word _ | .xor, .word _ | .shift _, .word _ => some 2
  | .not, .bool => some 1
  | _, _ => none

def testable : Test → Prim → Prop
  | .equal, _ => True
  | .compare _, .bool | .compare _, .word .w64 => False
  | .compare _, _ => True
  | .altCompare _, p => p = .str

def convertible : Prim → Prim → Prop
  | .word _, .int | .int, .word _ | .char, .int | .int, .char => True
  | .char, .word .w8 | .word .w8, .char => True
  | .float64, .word .w64 | .word .w64, .float64 => True
  | _, _ => False

end Hol2Lean.CakeML.Ref
