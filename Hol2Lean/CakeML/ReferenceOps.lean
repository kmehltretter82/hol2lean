import Hol2Lean.CakeML.Clock
import Hol2Lean.CakeML.Expansion
import Hol2Lean.CakeML.Canonical
import Hol2Lean.CakeML.Certificates

namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store Source.Facts

abbrev Has := typeV staticModel
abbrev StoreOK := typeStore Has

variable {c : Ctors} {m f : StoreTypes} {s : Memory Val} {v : Value expressions.Expr} {t : Ty}

theorem location {n} (hv : Has n c m v (Tref t)) (ok : ctOK c) :
    ∃ k, v = .loc True k ∧ flookup m k = some (.ref t) := by
  cases canonical (X := expressions) hv ok (by simp only [Tref,Primitive]; decide)
  case ref h => exact ⟨_,rfl,h⟩

theorem keep (ext : storeTypeExtension m f) {i} (h : Has i c m v t) : Has i c f v t :=
  typeVStable staticModel _ _ _ _ _ h _ _ (fun _ _ => id)
    (store_type_extension_weakS Nat CellType _ _ ext)

theorem snocRel {r : A → B → Prop} {x y} (last : r x y) :
    ∀ {xs ys}, listRel r xs ys → listRel r (xs ++ [x]) (ys ++ [y])
  | [], [], _ => ⟨last,True.intro⟩
  | _::_, _::_, h => ⟨h.1, snocRel last h.2⟩
  | [], _::_, h | _::_, [], h => False.elim h

theorem revRel {r : A → B → Prop} {xs ys} (h : listRel r xs ys) :
    listRel r xs.reverse ys.reverse := by
  induction xs generalizing ys <;> cases ys <;> simp_all [listRel]
  case cons.cons _ _ ih _ _ => exact snocRel h.1 (ih h.2)

/-- Reference operations always return a value. The foreign state is unchanged.
    Values and types are both in argument order in this lemma. -/
theorem primitive {op : Op} {ts vs} (ffi : Foreign α) (ok : ctOK c) (hs : StoreOK c s m)
    (ops : op = .alloc ∨ op = .read ∨ op = .write) (ht : typeOp op ts t) (free : checkFree 0 [] t)
    (args : listRel (Has 0 c m) vs ts) :
    ∃ f s' v, storeTypeExtension m f ∧ StoreOK c s' f ∧
      doTyped (s,ffi) op vs = some ((s',ffi),.val v) ∧ Has 0 c f v t := by
  rcases ops with rfl | rfl | rfl <;> simp only [typeOp] at ht
  · obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_|_⟩ <;> simp [listRel] at args
    obtain ⟨s',f,k,ext,ha,typed,hk⟩ :=
      store_alloc_type_sound staticModel c m s (.ref v) (.ref a) ⟨ok,hs,args⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    exact ⟨f,_,.loc True s.length,ext,typed,rfl,
      roll (.ref ⟨by simpa [Tref,checkFree] using free,hk⟩)⟩
  · subst ts
    rcases vs with _ | ⟨v,_|_⟩ <;> simp [listRel] at args
    obtain ⟨k,rfl,hk⟩ := location args ok
    obtain ⟨w,hw,typed⟩ := type_s_reference staticModel c s m k t ⟨hs,hk⟩
    exact ⟨m,s,w,store_type_extension_refl Nat CellType _,hs,
      by simp only [doTyped]; erw [hw]; rfl,typed⟩
  · obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_|⟨w,_|_⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,rfl,hk⟩ := location args.1 ok
    obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.ref w) (.ref a) k
      ⟨hs,hk,args.2⟩
    exact ⟨m,s',.con none [],store_type_extension_refl Nat CellType _,typed,
      by simp only [doTyped]; erw [writeRefEq,ha]; rfl,roll (.tuple True.intro)⟩

end Hol2Lean.CakeML.Ref
