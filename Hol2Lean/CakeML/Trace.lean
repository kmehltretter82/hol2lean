import Hol2Lean.CakeML.Certificates

/- A consumer of the exported contracts. The typing derivation only sees
   the next address and the type map. The execution only sees the store. -/
namespace Hol2Lean.CakeML.Trace
open Candle Candle.Faithful Store Source.Facts

inductive Write (V : Type) where
  | put (address : Nat) (cell : Cell V)
  | push (cell : Cell V)

noncomputable def run (s : Memory V) : List (Write V) → Option (Memory V)
  | [] => some s
  | .put k cell :: rest => (assign k cell s).bind fun s' => run s' rest
  | .push cell :: rest => run (alloc cell s).1 rest

inductive Typed (S : Static) (c : Ctors) :
    Nat → StoreTypes → List (Write (Value S.Expr)) → Nat → StoreTypes → Prop where
  | nil : Typed S c n e [] n e
  | put : flookup e k = some t → typeCell (typeV S) c e cell t →
      Typed S c n e rest m f → Typed S c n e (.put k cell :: rest) m f
  | push : typeCell (typeV S) c e cell t →
      Typed S c (n+1) (fupdate e (n,t)) rest m f → Typed S c n e (.push cell :: rest) m f

variable {S : Static} {c : Ctors} {e f : StoreTypes} {n m : Nat}
  {s : Memory (Value S.Expr)} {ws : List (Write (Value S.Expr))}

/-- The allocation contract gives an existential map. Its domain agrees
    with the new store, so its value is forced even away from the new key. -/
private theorem uniqueExtension {cell t}
    (hs : typeStore (typeV S) c s e) (ext : storeTypeExtension e f)
    (hs' : typeStore (typeV S) c (s ++ [cell]) f)
    (new : flookup f s.length = some t) : f = fupdate e (s.length,t) := by
  apply fmap_ext
  funext k
  by_cases hk : s.length = k
  · simp [← hk, flookup_update, new]
  rw [flookup_update, ite_eq_right hk]
  cases h : flookup e k with
  | some a => exact store_type_extension_weakS Nat CellType _ _ ext k a h
  | none =>
    cases hf : flookup f k with
    | none => rfl
    | some a =>
      obtain ⟨v,hv⟩ := (hs' k).1.mp ⟨a,hf⟩
      rw [lookupAppend hk] at hv
      obtain ⟨_,bad⟩ := (hs k).1.mpr ⟨v,hv⟩
      simp [h] at bad

theorem sound (w : Typed S c n e ws m f) (ctors : ctOK c)
    (hs : typeStore (typeV S) c s e) (len : s.length = n) :
    storeTypeExtension e f ∧
      ∃ s', run s ws = some s' ∧ s'.length = m ∧ typeStore (typeV S) c s' f := by
  induction w generalizing s with
  | nil => exact ⟨store_type_extension_refl Nat CellType _,s,rfl,len,hs⟩
  | put atKey cell _ ih =>
    obtain ⟨s',ha,hs'⟩ := store_assign_type_sound S _ _ _ _ _ _ ⟨hs,atKey,cell⟩
    have same : s'.length = s.length := by
      unfold assign at ha
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      rw [← Option.some.inj ha, List.length_set]
    simpa only [run,ha,Option.bind_some] using ih hs' (same.trans len)
  | push cell _ ih =>
    obtain ⟨s',e',i,ext,ha,hs',hi⟩ := store_alloc_type_sound S _ _ _ _ _ ⟨ctors,hs,cell⟩
    obtain ⟨a,b⟩ := Prod.mk.inj ha
    subst s' i
    have eq := uniqueExtension hs ext hs' hi
    rw [len] at eq
    subst e'
    obtain ⟨later,out⟩ := ih hs' (by simp [len])
    exact ⟨store_type_extension_trans Nat CellType _ _ _ ⟨ext,later⟩,out⟩

/-- Existing values keep their types, even when later writes allocate new
    cells or change the contents of locations reachable from those values. -/
theorem preserve (w : Typed S c n e ws m f) (ctors : ctOK c)
    (hs : typeStore (typeV S) c s e) (len : s.length = n)
    (hv : typeV S depth c e v t) : typeV S depth c f v t :=
  typeVStable S _ _ _ _ _ hv c f (fun _ _ => id)
    (store_type_extension_weakS Nat CellType _ _ (sound w ctors hs len).1)

end Hol2Lean.CakeML.Trace
