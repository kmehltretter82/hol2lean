import Hol2Lean.CakeML.WeakS

/- The store operations are polymorphic in the type of runtime values.
   No premise about typing is needed to execute or characterize them. -/
namespace Hol2Lean.CakeML
open Candle Candle.Faithful Classical

-- HOL4's word8 is a Boolean vector indexed by three doublings of one.
abbrev Twice (α : Type) := Sum α α
-- An infinite index type counts as a single element, as in HOL4.
abbrev Index (ι : Type) := Quot fun _ _ : ι => ¬Lib.finite fun _ : ι => True
abbrev Cart (α ι : Type) := Index ι → α
abbrev Byte := Cart Prop (Twice (Twice (Twice Unit)))

inductive ThunkMode where
  | evaluated | pending
  deriving Inhabited, DecidableEq

def thunkCase (m : ThunkMode) (a b : α) : α :=
  match m with | .evaluated => a | .pending => b

inductive Cell (α : Type u) where
  | ref (v : α)
  | bytes (vs : List Byte)
  | array (vs : List α)
  | thunk (m : ThunkMode) (v : α)

instance : Inhabited (Cell α) := ⟨.bytes []⟩

def cellCase (v : Cell α) (r : α → β) (b : List Byte → β) (a : List α → β)
    (t : ThunkMode → α → β) : β :=
  match v with
  | .ref x => r x
  | .bytes xs => b xs
  | .array xs => a xs
  | .thunk m x => t m x

def sameKind : Cell α → Cell α → Prop
  | .ref _, .ref _ | .bytes _, .bytes _ | .array _, .array _
  | .thunk .pending _, .thunk _ _ => True
  | _, _ => False

abbrev Memory (α : Type u) := List (Cell α)

def emptyStore : Memory α := []

def lookup (k : Nat) (s : Memory α) := s[k]?

def alloc (v : Cell α) (s : Memory α) := (s ++ [v], s.length)

noncomputable def assign (k : Nat) (v : Cell α) (s : Memory α) : Option (Memory α) :=
  match lookup k s with
  | some old => if sameKind old v then some (s.set k v) else none
  | none => none

def lupdate (x : α) (k : Nat) (xs : List α) := xs.set k x

def fevery (p : α × β → Prop) (m : FMap α β) := ∀ a b, flookup m a = some b → p (a,b)

inductive Stamp where
  | typeStamp (name : MLString) (index pos : Nat)
  | exnStamp (index : Nat)
  deriving Inhabited

def stampCase (s : Stamp) (f : MLString → Nat → Nat → α) (g : Nat → α) :=
  match s with | .typeStamp n i p => f n i p | .exnStamp i => g i

def sameType : Stamp → Stamp → Prop
  | .typeStamp _ i _, .typeStamp _ j _ => i = j
  | .exnStamp _, .exnStamp _ => True
  | _, _ => False

inductive Ty where
  | var (name : MLString)
  | db (index : Nat)
  | app (args : List Ty) (id : Nat)
  deriving Inhabited

def tyCase (t : Ty) (v : MLString → α) (d : Nat → α) (a : List Ty → Nat → α) :=
  match t with | .var n => v n | .db i => d i | .app ts i => a ts i

def checkFree (limit : Nat) (names : List MLString) : Ty → Prop
  | .var n => n ∈ names
  | .db i => i < limit
  | .app ts _ => ∀ t ∈ ts, checkFree limit names t

noncomputable def substType (s : FMap MLString Ty) : Ty → Ty
  | .var n => Lib.optionCase (flookup s n) (.var n) id
  | .db i => .db i
  | .app ts k => .app (ts.map (substType s)) k

-- The numbering and the primitive subset are checked against typeSystem.
def Tarray_num := 0
def Tbool_num := 1
def Tchar_num := 2
def Texn_num := 3
def Tfn_num := 4
def Tint_num := 5
def Tlist_num := 6
def Tref_num := 7
def Tstring_num := 8
def Ttup_num := 9
def Tvector_num := 10
def Tword64_num := 11
def Tword8_num := 12
def Tword8array_num := 13
def Tdouble_num := 14

def Tarray (t : Ty) : Ty := .app [t] Tarray_num
def Tbool : Ty := .app [] Tbool_num
def Tchar : Ty := .app [] Tchar_num
def Texn : Ty := .app [] Texn_num
def Tfn (a b : Ty) : Ty := .app [a,b] Tfn_num
def Tint : Ty := .app [] Tint_num
def Tlist (t : Ty) : Ty := .app [t] Tlist_num
def Tref (t : Ty) : Ty := .app [t] Tref_num
def Tstring : Ty := .app [] Tstring_num
def Ttup (ts : List Ty) : Ty := .app ts Ttup_num
def Tvector (t : Ty) : Ty := .app [t] Tvector_num
def Tword64 : Ty := .app [] Tword64_num
def Tword8 : Ty := .app [] Tword8_num
def Tword8array : Ty := .app [] Tword8array_num
def Tdouble : Ty := .app [] Tdouble_num

def primitiveTypes := [Tarray_num, Tchar_num, Texn_num, Tfn_num, Tint_num, Tref_num,
  Tstring_num, Ttup_num, Tvector_num, Tword64_num, Tword8_num, Tword8array_num, Tdouble_num]

/-- At legal indices HOL4's total EL agrees with ordinary list indexing. -/
theorem elValid [Nonempty α] (k : Nat) (xs : List α) (h : k < xs.length) :
    Lib.el k xs = xs[k] := match k, xs with
  | _, [] => False.elim (Nat.not_lt_zero _ h)
  | 0, _ :: _ => rfl
  | n+1, _ :: ys => elValid n ys (Nat.lt_of_succ_lt_succ h)

theorem lookupEq (k : Nat) (s : Memory α) :
    lookup k s = Lib.cond (k < s.length) (some (Lib.el k s)) none := by
  by_cases h : k < s.length
  · simp [lookup, Lib.cond, h, elValid k s h]
  · simp [lookup, Lib.cond, h]

theorem assignEq (k : Nat) (v : Cell α) (s : Memory α) :
    assign k v s = Lib.cond (k < s.length ∧ sameKind (Lib.el k s) v)
      (some (lupdate v k s)) none := by
  by_cases h : k < s.length <;> simp [assign, lookupEq, Lib.cond, h, lupdate]

theorem tyInduct {P : Ty → Prop} (var : ∀ n, P (.var n)) (db : ∀ i, P (.db i))
    (app : ∀ ts, (∀ t ∈ ts, P t) → ∀ i, P (.app ts i)) : ∀ t, P t :=
  Ty.rec (motive_1 := P) (motive_2 := fun ts => ∀ t ∈ ts, P t) var db
    (fun ts i h => app ts h i) nofun
    fun _ _ h ih _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (ih _)

end Hol2Lean.CakeML
