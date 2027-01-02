import Hol2Lean.CakeML.Constructors

/- A witness for good_ctMap. Only the predefined stamps constrained by
   CakeML's invariant are needed. This is not a full basis environment. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful

def initialEntries : List (Stamp × SignatureEntry) :=
  [(.exnStamp 0,[],[],Texn_num), (.exnStamp 1,[],[],Texn_num),
   (.exnStamp 2,[],[],Texn_num), (.exnStamp 3,[],[],Texn_num),
   (.typeStamp (lit "False") 0 0,[],[],Tbool_num),
   (.typeStamp (lit "True") 0 1,[],[],Tbool_num),
   (.typeStamp (lit "[]") 1 0,[lit "'a"],[],Tlist_num),
   (.typeStamp (lit "::") 1 1,[lit "'a"],[.var (lit "'a"), Tlist (.var (lit "'a"))],Tlist_num)]

def initialCtors : Ctors := alistToFmap initialEntries

private theorem member {a : A} {b : B} :
    ∀ {xs}, firstBinding xs a b → (a,b) ∈ xs
  | (_,_)::_, .inl ⟨rfl,rfl⟩ => .head _
  | _::_, .inr h => .tail _ (member h.2)

private def origin : Stamp → Option Nat
  | .typeStamp _ i _ => some i
  | .exnStamp _ => none

private def number : Nat → Option Nat
  | 1 => some 0
  | 6 => some 1
  | _ => none

private def valid (p : Stamp × SignatureEntry) : Prop :=
  let (s,ns,ts,i) := p
  (∀ t ∈ ts, checkFree 0 ns t) ∧ origin s = number i ∧
  match s with
  | .typeStamp .. => i ∉ primitiveTypes
  | .exnStamp _ => ns = [] ∧ i = Texn_num

private theorem entriesValid : ∀ p ∈ initialEntries, valid p := by
  simp [initialEntries,valid,origin,Tlist,checkFree]
  decide

theorem initialMem {s p} (h : flookup initialCtors s = some p) : (s,p) ∈ initialEntries :=
  member ((flookup_eq _ _ _).mp h)

private theorem atKey {s p} (h : flookup initialCtors s = some p) : valid (s,p) :=
  entriesValid _ (initialMem h)

private theorem ctorsOK : ctOK initialCtors := by
  refine ⟨fun s p h => (atKey h).1,fun _ _ _ _ h => (atKey h).2.2,
    fun _ _ _ _ _ _ h => (atKey h).2.2,?_⟩
  rintro s ns ts i r ms us ⟨a,b⟩
  have same := (atKey a).2.1.trans (atKey b).2.1.symm
  cases s <;> cases r <;> simp_all [origin,sameType]

private theorem absent {s : Stamp} (h : ∀ p : SignatureEntry, (s,p) ∉ initialEntries) :
    flookup initialCtors s = none := by
  cases e : flookup initialCtors s with
  | none => rfl
  | some p => exact False.elim (h p (initialMem e))

theorem initialGood : good initialCtors := by
  refine ⟨ctorsOK,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try (apply (flookup_eq _ _ _).mpr; simp [initialCtors,alistToFmap,initialEntries,firstBinding])
  all_goals
    rintro x pos ⟨a,b⟩
    apply absent
    simp [initialEntries] at a b ⊢
    exact fun _ _ _ => ⟨fun h k => (b h k).elim,fun h k => (a h k).elim⟩

end Hol2Lean.CakeML.Ref
