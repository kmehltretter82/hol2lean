import Hol2Lean.CakeML.Functions

/- Opening a module puts its contents in front of the environment. Local
   names that it redefines are hidden. -/
namespace Hol2Lean.CakeML
open Candle (MLString)
open Candle.Faithful Classical

variable {M N A B V : Type _}

theorem lookupJoin (xs ys : List (N × V)) (n : N) :
    Lib.lookup (xs ++ ys) n = (Lib.lookup xs n).or (Lib.lookup ys n) := by
  induction xs <;> simp_all [Lib.lookup]
  split <;> simp

/-- A module of the left namespace hides the whole module on the right. -/
theorem nsLookupAppend (a b : NS M N V) : ∀ i, nsLookup (nsAppend a b) i = match i with
    | .short _ => (nsLookup a i).or (nsLookup b i)
    | .long m _ => if nsLookupMod a [m] = none then nsLookup b i else nsLookup a i
  | .short n => by cases a; cases b; simp only [nsAppend,nsLookup,lookupJoin]
  | .long m i => by
    obtain ⟨xs,ms⟩ := a
    obtain ⟨ys,ns⟩ := b
    simp only [nsAppend,nsLookup,nsLookupMod,lookupJoin]
    obtain ⟨x,e⟩ : ∃ x, Lib.lookup ms m = x := ⟨_,rfl⟩
    cases x <;> simp [e,Lib.optionCase]

theorem modAppend (a b : NS M N V) (m : M) (p : List M) : nsLookupMod (nsAppend a b) (m::p) =
    if nsLookupMod a [m] = none then nsLookupMod b (m::p) else nsLookupMod a (m::p) := by
  obtain ⟨xs,ms⟩ := a
  obtain ⟨ys,ns⟩ := b
  simp only [nsAppend,nsLookupMod,lookupJoin]
  obtain ⟨x,e⟩ : ∃ x, Lib.lookup ms m = x := ⟨_,rfl⟩
  cases x <;> simp [e,Lib.optionCase]

theorem appendSome {a b : NS M N V} {i v} (h : nsLookup (nsAppend a b) i = some v) :
    nsLookup a i = some v ∨ nsLookup b i = some v := by
  rw [nsLookupAppend] at h
  cases i with
  | short n =>
    cases ha : nsLookup a (.short n) <;> simp [ha] at h
    · exact .inr h
    · exact .inl (congrArg some h)
  | long m i =>
    dsimp only at h
    split at h
    · exact .inr h
    · exact .inl h

variable {r : Ident M N → A → B → Prop} {s s' : NS M N A} {t t' : NS M N B}

theorem nsAll2.flip (h : nsAll2 r s t) : nsAll2 (fun i b a => r i a b) t s := ⟨h.2,h.1⟩

theorem nsAll2.mods (h : nsAll2 r s t) (p) : nsLookupMod s p = none ↔ nsLookupMod t p = none :=
  ⟨h.2.2 p,h.1.2 p⟩

theorem nsAll2.missing (h : nsAll2 r s t) {i} (e : nsLookup s i = none) : nsLookup t i = none := by
  cases found : nsLookup t i with
  | none => rfl
  | some b =>
    obtain ⟨a,ha,_⟩ := h.2.1 i b found
    exact absurd (e.symm.trans ha) nofun

private theorem appendSub (h : nsAll2 r s t) (k : nsAll2 r s' t') :
    nsSub r (nsAppend s s') (nsAppend t t') := by
  constructor
  · intro i a found
    rw [nsLookupAppend] at found ⊢
    cases i with
    | short n =>
      cases ha : nsLookup s (.short n) with
      | none =>
        simp only [ha,h.missing ha,Option.none_or] at found ⊢
        exact k.1.1 _ _ found
      | some x =>
        obtain ⟨b,hb,ab⟩ := h.1.1 _ _ ha
        simp only [ha,hb,Option.some_or,Option.some.injEq] at found ⊢
        exact ⟨b,rfl,found ▸ ab⟩
    | long m i =>
      simp only [h.mods [m]] at found ⊢
      split at found <;> rename_i e <;> simp only [e,ite_true,ite_false]
      · exact k.1.1 _ _ found
      · exact h.1.1 _ _ found
  · intro p
    cases p with
    | nil => cases t; cases t'; simp [nsAppend,nsLookupMod]
    | cons m p =>
      rw [modAppend,modAppend]
      simp only [h.mods [m]]
      split
      · exact k.1.2 _
      · exact h.1.2 _

theorem nsAll2.append (h : nsAll2 r s t) (k : nsAll2 r s' t') :
    nsAll2 r (nsAppend s s') (nsAppend t t') :=
  ⟨appendSub h k,appendSub h.flip k.flip⟩

/-- Only the results of lookups matter. -/
theorem nsAll2.congr (h : nsAll2 r s t) (values : ∀ i, nsLookup t' i = nsLookup t i)
    (modules : ∀ p, nsLookupMod t' p = none ↔ nsLookupMod t p = none) : nsAll2 r s t' :=
  ⟨⟨fun i a found => values i ▸ h.1.1 i a found,fun p e => h.1.2 p ((modules p).mp e)⟩,
   fun i b found => h.2.1 i b (values i ▸ found),fun p e => (modules p).mpr (h.2.2 p e)⟩

/-- Selecting a module, where the empty path selects nothing. -/
noncomputable def nsOpen (path : List M) (s : NS M N V) : Option (NS M N V) :=
  Lib.cond (path = []) none (nsLookupMod s path)

def within (path : List M) (i : Ident M N) : Ident M N := path.foldr .long i

theorem lookupWithin {o : NS M N V} (i) : ∀ {path} {s : NS M N V}, nsLookupMod s path = some o →
    nsLookup s (within path i) = nsLookup o i
  | [], s, h => by cases s; simp only [nsLookupMod] at h; cases h; rfl
  | m::path, .bind xs ms, h => by
    simp only [nsLookupMod,within,List.foldr_cons,nsLookup] at h ⊢
    cases e : Lib.lookup ms m <;> simp only [e,Lib.optionCase] at h ⊢
    · cases h
    · exact lookupWithin i h

theorem modWithin {o : NS M N V} (q) : ∀ {path} {s : NS M N V}, nsLookupMod s path = some o →
    nsLookupMod s (path ++ q) = nsLookupMod o q
  | [], s, h => by cases s; simp only [nsLookupMod] at h; cases h; rfl
  | m::path, .bind xs ms, h => by
    simp only [nsLookupMod,List.cons_append] at h ⊢
    cases e : Lib.lookup ms m <;> simp only [e,Lib.optionCase] at h ⊢
    · cases h
    · exact modWithin q h

theorem openFound {o s : NS M N V} {path} (h : nsOpen path s = some o) : nsLookupMod s path = some o := by
  unfold nsOpen Lib.cond at h
  split at h
  · cases h
  · exact h

theorem openLookup {o s : NS M N V} {path i v} (h : nsOpen path s = some o) (entry : nsLookup o i = some v) :
    nsLookup s (within path i) = some v := (lookupWithin i (openFound h)).trans entry

private theorem openSub {q : A → B → Prop} {path} {o : NS M N A} {o' : NS M N B}
    (h : nsSub (fun _ => q) s t) (x : nsLookupMod s path = some o) (y : nsLookupMod t path = some o') :
    nsSub (fun _ => q) o o' := by
  constructor
  · intro i a found
    obtain ⟨b,hb,ab⟩ := h.1 (within path i) a ((lookupWithin i x).trans found)
    exact ⟨b,(lookupWithin i y).symm.trans hb,ab⟩
  · intro p e
    exact (modWithin p x).symm.trans (h.2 (path ++ p) ((modWithin p y).trans e))

/-- The relation must not depend on names, because opening shortens them. -/
theorem nsAll2.opened {q : A → B → Prop} {path} {o' : NS M N B} (h : nsAll2 (fun _ => q) s t)
    (e : nsOpen path t = some o') : ∃ o, nsOpen path s = some o ∧ nsAll2 (fun _ => q) o o' := by
  have y := openFound e
  cases x : nsLookupMod s path with
  | none => exact absurd (((h.mods path).mp x).symm.trans y) nofun
  | some o =>
    refine ⟨o,?_,openSub h.1 x y,openSub h.2 y x⟩
    unfold nsOpen Lib.cond at e ⊢
    split at e <;> simp_all

/-- Hide some local names but keep every type binder. -/
noncomputable def mask (hidden : MLString → Prop) : Context → Context
  | .empty => .empty
  | .tvar n d => .tvar n (mask hidden d)
  | .name x n t d => Lib.cond (hidden x) (mask hidden d) (.name x n t (mask hidden d))

variable {hidden : MLString → Prop} {d : Context}

@[simp] theorem maskTvs : numTvs (mask hidden d) = numTvs d := by
  induction d <;> simp_all [mask,numTvs]
  unfold Lib.cond
  split <;> simp_all [numTvs]

theorem maskOK (h : okContext d) : okContext (mask hidden d) := by
  induction d with
  | empty => exact h
  | tvar n d ih => exact ih h
  | name x n t d ih =>
    unfold mask Lib.cond
    split
    · exact ih h.2
    · exact ⟨maskTvs.symm ▸ h.1,ih h.2⟩

theorem maskBind (n : Nat) : mask hidden (bindTvar n d) = bindTvar n (mask hidden d) := by
  unfold bindTvar
  split <;> rfl

def hides (o : NS M MLString V) (x : MLString) : Prop := (nsLookup o (.short x)).isSome

theorem bindLookup [DecidableEq N] {x : N} {a : V} {e : NS M N V} (i : Ident M N) :
    nsLookup (nsBind x a e) i = match i with
      | .short n => if x = n then some a else nsLookup e i
      | .long .. => nsLookup e i := by
  cases e <;> cases i <;> simp [nsBind,nsLookup,Lib.lookup]

theorem maskLookup (o e : NS M MLString (Nat × Ty)) (i) :
    nsLookup (addContext (mask (hides o) d) (nsAppend o e)) i = nsLookup (nsAppend o (addContext d e)) i := by
  induction d generalizing i with
  | empty => rfl
  | tvar n d ih => exact ih i
  | name x n t d ih =>
    unfold mask Lib.cond
    split <;> rename_i h
    · rw [ih,nsLookupAppend,nsLookupAppend]
      cases i with
      | short y =>
        simp only [addContext,bindLookup]
        split
        · subst x
          obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp h
          rw [e]; rfl
        · rfl
      | long => simp only [addContext,bindLookup]
    · simp only [addContext,bindLookup]
      cases i with
      | short y =>
        simp only [ih,nsLookupAppend,bindLookup]
        split
        · subst x
          rw [Option.not_isSome_iff_eq_none.mp h]; rfl
        · rfl
      | long => simp only [ih,nsLookupAppend,bindLookup]

theorem bindMod {x : N} {a : V} {e : NS M N V} (p) : nsLookupMod (nsBind x a e) p = none ↔ nsLookupMod e p = none := by
  cases e; cases p <;> simp [nsBind,nsLookupMod]

theorem contextMod {e : NS M MLString (Nat × Ty)} (p) :
    nsLookupMod (addContext d e) p = none ↔ nsLookupMod e p = none := by
  induction d with
  | empty => rfl
  | tvar _ _ ih => exact ih
  | name _ _ _ _ ih => exact (bindMod p).trans ih

/-- Local names never hide a module. -/
theorem contextOpen {e : NS M MLString (Nat × Ty)} (path) : nsOpen path (addContext d e) = nsOpen path e := by
  cases path with
  | nil => simp [nsOpen,Lib.cond]
  | cons m p =>
    simp only [nsOpen,Lib.cond,reduceCtorEq,ite_false]
    induction d with
    | empty => rfl
    | tvar _ _ ih => exact ih
    | name x n t d ih =>
      rw [← ih,addContext]
      cases addContext d e; rfl

theorem maskMod (o e : NS M MLString (Nat × Ty)) (p) :
    nsLookupMod (addContext (mask hidden d) (nsAppend o e)) p = none ↔
      nsLookupMod (nsAppend o (addContext d e)) p = none := by
  rw [contextMod]
  cases p with
  | nil => simp [nsLookupMod]
  | cons m p =>
    rw [modAppend,modAppend]
    split
    · exact (contextMod _).symm
    · rfl

end Hol2Lean.CakeML
