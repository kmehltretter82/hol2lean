import Hol2Lean.CakeML.Functions

namespace Hol2Lean.CakeML
open Candle Candle.Faithful Store

private theorem relatedLengths {r : A → B → Prop} :
    ∀ {xs ys}, listRel r xs ys → List.length ys = List.length xs
  | [], [], _ => rfl
  | _::_, _::_, h => congrArg Nat.succ (relatedLengths h.2)
  | [], _::_, h | _::_, [], h => False.elim h

/-- Inverting a primitive type rules out user-defined constructors.
    Recursive closures can occur only at function types. -/
inductive Form (X : Expressions) (n : Nat) (c : Ctors) (s : StoreTypes) :
    Value X.Expr → Ty → Prop where
  | int : Form X n c s (.lit (.int x)) Tint
  | char : Form X n c s (.lit (.char x)) Tchar
  | str : Form X n c s (.lit (.str x)) Tstring
  | word8 : Form X n c s (.lit (.word8 x)) Tword8
  | word64 : Form X n c s (.lit (.word64 x)) Tword64
  | float64 : Form X n c s (.lit (.float64 x)) Tdouble
  | tuple : List.length ts = List.length vs → Form X n c s (.con none vs) (Ttup ts)
  | closure : Form X n c s (.closure e x body) (Tfn a b)
  | recclosure : Form X n c s (.recclosure e fs x) (Tfn a b)
  | ref : flookup s k = some (.ref t) → Form X n c s (.loc True k) (Tref t)
  | bytes : flookup s k = some .bytes → Form X n c s (.loc True k) Tword8array
  | array : flookup s k = some (.array t) → Form X n c s (.loc True k) (Tarray t)
  | vector : (∀ w ∈ vs, typeV X.toStatic n c s w t) → Form X n c s (.vector vs) (Tvector t)

variable {X : Expressions} {n : Nat} {c : Ctors} {s : StoreTypes}
  {v : Value X.toStatic.Expr} {t : Ty}

def Primitive : Ty → Prop
  | .app _ i => i ∈ primitiveTypes ∧ i ≠ Texn_num
  | _ => False

private theorem notPrimitive {tag names fields i} (ok : ctOK c)
    (entry : flookup c tag = some (names,fields,i)) (prim : Primitive (.app args i)) : False := by
  cases tag with
  | typeStamp => exact ok.2.2.1 _ _ _ _ _ _ entry prim.1
  | exnStamp => exact prim.2 (ok.2.1 _ _ _ _ entry).2

theorem canonical (h : typeV X.toStatic n c s v t) (ok : ctOK c)
    (prim : Primitive t) : Form X n c s v t := by
  cases unroll h with
  | int => exact .int
  | char => exact .char
  | str => exact .str
  | word8 => exact .word8
  | word64 => exact .word64
  | float64 => exact .float64
  | con ht => exact False.elim (notPrimitive ok ht.2.2.2 prim)
  | tuple ht => exact .tuple (relatedLengths ht)
  | closure => exact .closure
  | recclosure ht =>
    obtain ⟨a,b,e,_⟩ := Functions.shape (X := X) ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.1
    subst t
    exact .recclosure
  | ref ht => exact .ref ht.2
  | bytes ht => exact .bytes ht
  | array ht => exact .array ht.2
  | vector ht => exact .vector ht.2

end Hol2Lean.CakeML
