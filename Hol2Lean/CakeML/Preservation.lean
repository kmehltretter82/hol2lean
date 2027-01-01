import Hol2Lean.CakeML.Memory

/- Assignment depends only on the shape of the cell typing rules. Allocation
   also requires preservation of existing value typings under extension. -/
namespace Hol2Lean.CakeML
open Candle Candle.Faithful Store

inductive CellType where
  | ref (t : Ty) | bytes | array (t : Ty)
  deriving Inhabited

def cellTypeCase (t : CellType) (r : Ty → α) (b : α) (a : Ty → α) :=
  match t with | .ref x => r x | .bytes => b | .array x => a x

abbrev SignatureEntry := List MLString × List Ty × Nat
abbrev Ctors := FMap Stamp SignatureEntry
abbrev StoreTypes := FMap Nat CellType

def ctOK (c : Ctors) : Prop :=
  fevery (fun (_,names,ts,_) => ∀ t ∈ ts, checkFree 0 names t) c ∧
  (∀ i ns ts ti, flookup c (.exnStamp i) = some (ns,ts,ti) → ns = [] ∧ ti = Texn_num) ∧
  (∀ n i p ns ts ti, flookup c (.typeStamp n i p) = some (ns,ts,ti) → ti ∉ primitiveTypes) ∧
  (∀ s ns ts ti r ms us,
    flookup c s = some (ns,ts,ti) ∧ flookup c r = some (ms,us,ti) → sameType s r)

abbrev ValueTyping (V : Type) := Nat → Ctors → StoreTypes → V → Ty → Prop

def typeCell (R : ValueTyping V) (c : Ctors) (e : StoreTypes) : Cell V → CellType → Prop
  | .ref v, .ref t => R 0 c e v t
  | .bytes _, .bytes => True
  | .array vs, .array t => ∀ v ∈ vs, R 0 c e v t
  | _, _ => False

def typeStore (R : ValueTyping V) (c : Ctors) (s : Memory V) (e : StoreTypes) : Prop :=
  ∀ k, ((∃ t, flookup e k = some t) ↔ ∃ v, lookup k s = some v) ∧
    ∀ t v, flookup e k = some t ∧ lookup k s = some v → typeCell R c e v t

variable {V : Type} {R : ValueTyping V} {c d : Ctors} {s : Memory V} {e f : StoreTypes}
  {v w : Cell V} {t : CellType} {k : Nat}

theorem readTyped (hs : typeStore R c s e) (hk : flookup e k = some t) :
    ∃ v, lookup k s = some v ∧ typeCell R c e v t :=
  ((hs k).1.mp ⟨_,hk⟩).elim fun v hv => ⟨v,hv,(hs k).2 _ _ ⟨hk,hv⟩⟩

theorem sameKindTyped (a : typeCell R c e v t) (b : typeCell R c e w t) : sameKind v w := by
  cases t <;> cases v <;> cases w <;> simp_all [typeCell, sameKind]

theorem assignSound (hs : typeStore R c s e) (hk : flookup e k = some t)
    (hv : typeCell R c e v t) :
    ∃ s', assign k v s = some s' ∧ typeStore R c s' e := by
  obtain ⟨old, ho, typed⟩ := readTyped hs hk
  refine ⟨s.set k v, by simp [assign, ho, sameKindTyped typed hv], fun j => ?_⟩
  by_cases h : k = j
  · simp [← h, hk, lookup, List.getElem?_set_self (List.getElem?_eq_some_iff.mp ho).choose, hv]
  · simpa only [lookup, List.getElem?_set_ne h] using hs j

theorem reference (hs : typeStore R c s e) {a} (hk : flookup e k = some (.ref a)) :
    ∃ x, lookup k s = some (.ref x) ∧ R 0 c e x a := by
  obtain ⟨old, ho, typed⟩ := readTyped hs hk
  cases old <;> first | exact ⟨_,ho,typed⟩ | exact False.elim typed

def weakCT (large small : FMap α β) := submap small large

/-- Store preservation needs no change of the type variable context. -/
def Stable (R : ValueTyping V) : Prop :=
  ∀ n c e v t, R n c e v t → ∀ d f, weakCT d c → weakS f e → R n d f v t

theorem weakenCell (stable : Stable R) (a : typeCell R c e v t)
    (cd : weakCT d c) (ef : weakS f e) : typeCell R d f v t := by
  cases v <;> cases t <;> simp_all only [typeCell]
  · exact stable _ _ _ _ _ a _ _ cd ef
  · exact fun x hx => stable _ _ _ _ _ (a x hx) _ _ cd ef

theorem weakenStore (stable : Stable R) (h : typeStore R c s e) (cd : weakCT d c) :
    typeStore R d s e :=
  fun i => ⟨(h i).1,fun t v hv => weakenCell stable ((h i).2 t v hv) cd (fun _ _ => id)⟩

theorem freshUpdate {m : FMap α β} {k : α} (hk : flookup m k = none) (v : β) :
    storeTypeExtension m (fupdate m (k,v)) := by
  refine ⟨fupdate fempty (k,v), fmap_ext (funext fun j => ?_), fun j => ?_⟩
  all_goals by_cases hj : k = j <;> simp_all [lookupUnion, flookup_update, flookup_empty, optionCase]

theorem freshEnd (hs : typeStore R c s e) : flookup e s.length = none := by
  have := (hs s.length).1
  cases h : flookup e s.length <;> simp_all [lookup]

theorem lookupAppend {i : Nat} (hi : s.length ≠ i) :
    lookup i (s ++ [v]) = lookup i s := by
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · simpa [lookup, Nat.le_of_lt h] using Nat.succ_le_of_lt h
  · exact List.getElem?_append_left h

theorem allocSound (stable : Stable R) (hs : typeStore R c s e) (hv : typeCell R c e v t) :
    ∃ s' e' n, storeTypeExtension e e' ∧ alloc v s = (s',n) ∧
      typeStore R c s' e' ∧ flookup e' n = some t := by
  have ext := freshUpdate (freshEnd hs) t
  have keep := store_type_extension_weakS Nat CellType _ _ ext
  refine ⟨s ++ [v], _, s.length, ext, rfl, fun i => ?_, by simp [flookup_update]⟩
  by_cases hi : s.length = i
  · simp [← hi, lookup, flookup_update, weakenCell stable hv (d := c) (fun _ _ => id) keep]
  · rw [lookupAppend hi, flookup_update, ite_eq_right hi]
    exact ⟨(hs i).1,fun t v h => weakenCell stable ((hs i).2 t v h) (fun _ _ => id) keep⟩

end Hol2Lean.CakeML
