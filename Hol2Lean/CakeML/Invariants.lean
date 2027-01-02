import Hol2Lean.CakeML.DeclarationTyping
import Hol2Lean.CakeML.EvalSound

/- The invariant that running declarations preserves. New datatypes and
   exceptions extend the table of constructors, so the table may grow along
   with the types of the store. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString FMap alistToFmap firstBinding)
open Candle.Faithful Store Source.Facts

private theorem mapBinding (h : β → γ) : ∀ (l : List (α × β)) a c,
    firstBinding (l.map fun p => (p.1,h p.2)) a c ↔ ∃ b, firstBinding l a b ∧ h b = c
  | [], _, _ => by simp [firstBinding]
  | (x,y)::l, a, c => by
    simp only [List.map_cons,firstBinding,mapBinding h l]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨ne,b,at_,rfl⟩)
      · exact ⟨y,.inl ⟨rfl,rfl⟩,rfl⟩
      · exact ⟨b,.inr ⟨ne,at_⟩,rfl⟩
    · rintro ⟨b,⟨rfl,rfl⟩ | ⟨ne,at_⟩,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨ne,b,at_,rfl⟩

/-- Apply a function to every value of a finite map. -/
def mapRange (h : β → γ) (m : FMap α β) : FMap α γ :=
  ⟨fun a c => ∃ b, m.val a b ∧ h b = c,by
    obtain ⟨_,l,rfl⟩ := m
    exact ⟨l.map fun p => (p.1,h p.2),funext fun a => funext fun c => propext (mapBinding h l a c).symm⟩⟩

theorem lookupRange (h : β → γ) (m : FMap α β) (a : α) : flookup (mapRange h m) a = (flookup m a).map h := by
  apply Option.ext
  intro c
  rw [flookup_eq]
  simp only [Option.map_eq_some_iff,flookup_eq]
  rfl

theorem domIff {m : FMap α β} {a : α} : fdom m a ↔ ∃ b, flookup m a = some b :=
  exists_congr fun _ => (flookup_eq _ _ _).symm

/-- The numbers of the datatypes that have a constructor in the table. -/
def idsOf (c : FMap Stamp (A × B × C)) : C → Prop := frange (mapRange (Lib.compose Prod.snd Prod.snd) c)

theorem idsIff {c : FMap Stamp (A × B × C)} {i : C} : idsOf c i ↔ ∃ k e, flookup c k = some e ∧ e.2.2 = i := by
  constructor
  · rintro ⟨k,e,h,rfl⟩
    exact ⟨k,e,(flookup_eq _ _ _).mpr h,rfl⟩
  · rintro ⟨k,e,h,rfl⟩
    exact ⟨k,e,(flookup_eq _ _ _).mp h,rfl⟩

/-- The numbers in `ids` are still free, and so are all stamps from the
    counters of the state on. -/
def consistent (s : State α) (ids : C → Prop) (c : FMap Stamp (A × B × C)) : Prop :=
  disjoint ids (idsOf c) ∧ ∀ k id pos,
    (fdom c (.typeStamp k id pos) → id < s.nextType) ∧ (fdom c (.exnStamp id) → id < s.nextExn)

/-- All constructors of the datatype with number `i`. -/
def signature (c : FMap Stamp (A × B × C)) (i : C) (e : MLString × Nat × Nat × A × B) : Prop :=
  flookup c (.typeStamp e.1 e.2.1 e.2.2.1) = some (e.2.2.2.1,e.2.2.2.2,i)

/-- Only datatypes with numbers in `ids` have got new constructors. -/
def keepsTypes (ids : C → Prop) (c d : FMap Stamp (A × B × C)) : Prop :=
  ∀ i, ¬ids i → signature d i = signature c i

structure Invariant (s : State α) (env : Env) (c : Ctors) (m : StoreTypes) (ids : Nat → Prop) (g : TypeEnv) :
    Prop where
  types : okEnv g
  ctors : good c
  stamps : consistent s ids c
  values : typeEnv Has c m env g
  store : StoreOK c s.refs m

/-- How a declaration may extend the constructors and the store. -/
structure Grows (ids : Nat → Prop) (c d : Ctors) (m f : StoreTypes) : Prop where
  ctors : weakCT d c
  keeps : keepsTypes ids c d
  fresh : ∀ i, idsOf d i → idsOf c i ∨ ids i
  store : storeTypeExtension m f

variable {c d e : Ctors} {m f j : StoreTypes} {is js : Nat → Prop} {env inner : Env} {g o : TypeEnv}

theorem Grows.refl (c : Ctors) (m : StoreTypes) : Grows is c c m m :=
  ⟨fun _ _ => id,fun _ _ => rfl,fun _ => .inl,extensionRefl m⟩

theorem Grows.onlyStore (ext : storeTypeExtension m f) : Grows is c c m f :=
  ⟨fun _ _ => id,fun _ _ => rfl,fun _ => .inl,ext⟩

theorem Grows.trans (a : Grows is c d m f) (b : Grows js d e f j) : Grows (Lib.union is js) c e m j where
  ctors := fun k v h => b.ctors k v (a.ctors k v h)
  keeps := fun i out => (b.keeps i fun h => out (.inr h)).trans (a.keeps i fun h => out (.inl h))
  fresh := fun i h => (b.fresh i h).elim (fun h => (a.fresh i h).imp_right .inl) fun h => .inr (.inr h)
  store := extensionTrans a.store b.store

theorem Grows.mono (a : Grows is c d m f) (sub : ∀ i, is i → js i) : Grows js c d m f :=
  ⟨a.ctors,fun i out => a.keeps i fun h => out (sub i h),fun i h => (a.fresh i h).imp_right (sub i),a.store⟩

theorem weakenEnv (h : typeEnv Has c m env g) (ct : weakCT d c) (ext : storeTypeExtension m f) :
    typeEnv Has d f env g :=
  ⟨nsAll2Mono h.1 fun _ _ _ => ctorMono ct,nsAll2Mono h.2 fun _ _ _ hv =>
    weakenValue hv (.inl rfl) ct (store_type_extension_weakS Nat CellType _ _ ext)⟩

theorem appendEnv {outer : Env} {u : TypeEnv} (h : typeEnv Has c m inner o) (k : typeEnv Has c m outer u) :
    typeEnv Has c m (extendEnv inner outer) (extendTypes o u) := ⟨h.1.append k.1,h.2.append k.2⟩

theorem emptyEnv : typeEnv Has c m ⟨nsEmpty,nsEmpty⟩ emptyTypes := ⟨relEmpty,relEmpty⟩

theorem liftEnv (h : typeEnv Has c m env g) (k : MLString) :
    typeEnv Has c m ⟨nsLift k env.v,nsLift k env.c⟩ (liftTypes k g) :=
  ⟨relLift (q := typeCtor c ()) k h.1,relLift (q := fun v (p : Nat × Ty) => Has p.1 c m v p.2) k h.2⟩

theorem extendEnvAssoc (a b c : Env) : extendEnv (extendEnv a b) c = extendEnv a (extendEnv b c) := by
  simp only [extendEnv,appendAssoc]
theorem extendTypesAssoc (a b c : TypeEnv) : extendTypes (extendTypes a b) c = extendTypes a (extendTypes b c) := by
  simp only [extendTypes,appendAssoc]
theorem extendEnvEmpty (a : Env) : extendEnv ⟨nsEmpty,nsEmpty⟩ a = a := by
  simp only [extendEnv,emptyAppend]

section
variable {α : Type u} {s t : State α}

theorem consistent.counters {ids : Nat → Prop} (h : consistent s ids c) (nt : t.nextType = s.nextType)
    (ne : t.nextExn = s.nextExn) : consistent t ids c := by
  unfold consistent
  rw [nt,ne]
  exact h

/-- Evaluating an expression changes only the store. -/
theorem Invariant.step (h : Invariant s env c m is g) (ext : storeTypeExtension m f) (store : StoreOK c t.refs f)
    (nt : t.nextType = s.nextType) (ne : t.nextExn = s.nextExn) : Invariant t env c f is g :=
  ⟨h.types,h.ctors,h.stamps.counters nt ne,weakenEnv h.values (fun _ _ => id) ext,store⟩

theorem Invariant.extend (h : Invariant s env c m is g) (ok : okEnv o) (typed : typeEnv Has c m inner o) :
    Invariant s (extendEnv inner env) c m is (extendTypes o g) :=
  ⟨okExtend h.types ok,h.ctors,h.stamps,appendEnv typed h.values,h.store⟩

theorem Invariant.fewer (h : Invariant s env c m is g) (sub : ∀ i, js i → is i) : Invariant s env c m js g :=
  ⟨h.types,h.ctors,⟨fun i mem => h.stamps.1 i (sub i mem),h.stamps.2⟩,h.values,h.store⟩

/-- After a declaration, the numbers reserved for the next ones are still free. -/
theorem Invariant.reserve (h : Invariant t inner d f Lib.empty o) (before : Invariant s env c m (Lib.union is js) g)
    (grown : Grows is c d m f) (apart : disjoint is js) : Invariant t inner d f js o :=
  ⟨h.types,h.ctors,⟨fun i mem used => (grown.fresh i used).elim (before.stamps.1 i (.inr mem)) fun own =>
    apart i own mem,h.stamps.2⟩,h.values,h.store⟩

/-- An exception discards the environments of the declarations it interrupts. -/
theorem Invariant.restore (h : Invariant t inner d f Lib.empty o) (before : Invariant s env c m is g)
    (grown : Grows js c d m f) : Invariant t env d f Lib.empty g :=
  ⟨before.types,h.ctors,h.stamps,weakenEnv before.values grown.ctors grown.store,h.store⟩
end

/-- The possible results of well-typed declarations. Only type errors are
    excluded. -/
inductive DecOK {α : Type u} (ids : Nat → Prop) (c : Ctors) (m : StoreTypes) (env : Env) (g o : TypeEnv) :
    State α × Result Env Val → Prop where
  | bound {s inner} (d f) : Grows ids c d m f → typeEnv Has d f inner o →
      Invariant s (extendEnv inner env) d f Lib.empty (extendTypes o g) → DecOK ids c m env g o (s,.val inner)
  | raised {s x} (d f) : Grows ids c d m f → Has 0 d f x Texn → Invariant s env d f Lib.empty g →
      DecOK ids c m env g o (s,.err (.raise x))
  | stopped {s a} (d f) : Grows ids c d m f → a ≠ .typeError → DecOK ids c m env g o (s,.err (.abort a))

end Hol2Lean.CakeML.Ref
