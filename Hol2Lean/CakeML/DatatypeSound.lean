import Hol2Lean.CakeML.Invariants

/- New datatypes and exceptions. Their constructors get stamps that are not
   in use yet, so all earlier values keep their types. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString FMap alistToFmap firstBinding)
open Candle.Faithful Store Source.Facts

variable {c : Ctors} {m f : StoreTypes} {ids : Nat → Prop} {env : Env} {g o : TypeEnv}

/-- The signatures of a group of datatypes, numbered from `n`. -/
noncomputable def newCtors (e : AbbrevEnv) : Nat → List TypeDef → List Nat → List (Stamp × SignatureEntry)
  | n, (xs,_,cs)::ts, i::is =>
    cs.mapIdx (fun pos k => (.typeStamp k.1 n pos,xs,k.2.map (astType e),i)) ++ newCtors e (n + 1) ts is
  | _, _, _ => []

/-- Where an entry comes from: datatype `j` of the group and its constructor `pos`. -/
structure Origin (e : AbbrevEnv) (n : Nat) (ts : List TypeDef) (is : List Nat) (k : Stamp) (p : SignatureEntry)
    (j pos : Nat) : Prop where
  found : ∃ t i cn args, ts[j]? = some t ∧ is[j]? = some i ∧ t.2.2[pos]? = some (cn,args) ∧
    k = .typeStamp cn (n + j) pos ∧ p = (t.1,args.map (astType e),i)

theorem newOrigin {e : AbbrevEnv} : ∀ {ts is n k p}, (k,p) ∈ newCtors e n ts is → ∃ j pos, Origin e n ts is k p j pos
  | [], _, _, _, _, h => by simp [newCtors] at h
  | _::_, [], _, _, _, h => by simp [newCtors] at h
  | (xs,name,cs)::ts, i::is, n, k, p, h => by
    rw [newCtors,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨pos,lt,eq⟩ := List.getElem_of_mem h
      rw [List.length_mapIdx] at lt
      rw [List.getElem_mapIdx] at eq
      cases eq
      exact ⟨0,pos,⟨_,_,cs[pos].1,cs[pos].2,rfl,rfl,List.getElem?_eq_getElem lt,rfl,rfl⟩⟩
    · obtain ⟨j,pos,t,i,cn,args,a,b,at_,rfl,rfl⟩ := newOrigin h
      exact ⟨j + 1,pos,t,i,cn,args,a,b,at_,by rw [Nat.add_right_comm,Nat.add_assoc],rfl⟩

/-- Each stamp occurs once. -/
theorem newUnique {e : AbbrevEnv} {n ts is k p q} (a : (k,p) ∈ newCtors e n ts is) (b : (k,q) ∈ newCtors e n ts is) :
    p = q := by
  obtain ⟨j,pos,t,i,cn,args,ht,hi,hc,rfl,rfl⟩ := newOrigin a
  obtain ⟨l,at_,u,i',cn',args',hu,hi',hc',same,rfl⟩ := newOrigin b
  obtain ⟨rfl,num,rfl⟩ := Stamp.typeStamp.inj same
  obtain rfl : j = l := Nat.add_left_cancel num
  cases ht.symm.trans hu
  cases hi.symm.trans hi'
  cases hc.symm.trans hc'
  rfl

theorem bindingOnce {l : List (A × B)} (once : ∀ a b c, (a,b) ∈ l → (a,c) ∈ l → b = c) {a b} :
    flookup (alistToFmap l) a = some b ↔ (a,b) ∈ l := by
  rw [flookup_eq]
  have sound : ∀ {l : List (A × B)} {a b}, firstBinding l a b → (a,b) ∈ l := by
    intro l
    induction l with
    | nil => exact fun h => h.elim
    | cons p l ih => exact fun h => h.elim (fun h => h.1 ▸ h.2 ▸ .head _) fun h => .tail _ (ih h.2)
  have found : ∀ {l : List (A × B)} {a b}, (a,b) ∈ l → ∃ c, firstBinding l a c := by
    intro l
    induction l with
    | nil => nofun
    | cons p l ih =>
      intro a b h
      by_cases e : a = p.1
      · exact ⟨p.2,.inl ⟨e,rfl⟩⟩
      · cases h with
        | head => exact absurd rfl e
        | tail _ h => exact (ih h).imp fun _ h => .inr ⟨e,h⟩
  refine ⟨sound,fun h => ?_⟩
  obtain ⟨x,hx⟩ := found h
  exact once _ _ _ (sound hx) h ▸ hx

/-- The table with the constructors of the new datatypes. -/
noncomputable def addTypes (e : AbbrevEnv) (n : Nat) (ts : List TypeDef) (is : List Nat) (c : Ctors) : Ctors :=
  funion (alistToFmap (newCtors e n ts is)) c

section
variable {e : AbbrevEnv} {n : Nat} {ts : List TypeDef} {is : List Nat}

theorem addedNew {k p} (h : (k,p) ∈ newCtors e n ts is) : flookup (addTypes e n ts is c) k = some p := by
  rw [addTypes,lookupUnion,(bindingOnce fun _ _ _ => newUnique).mpr h]
  rfl

theorem addedCases {k p} (h : flookup (addTypes e n ts is c) k = some p) :
    (k,p) ∈ newCtors e n ts is ∨ flookup c k = some p := by
  rw [addTypes,lookupUnion] at h
  cases found : flookup (alistToFmap (newCtors e n ts is)) k with
  | none => rw [found] at h; exact .inr h
  | some q =>
    rw [found] at h
    cases h
    exact .inl ((bindingOnce fun _ _ _ => newUnique).mp found)

/-- Stamps below the counter are not touched. -/
theorem addedOld {k} (old : ∀ x id pos, k = .typeStamp x id pos → id < n) :
    flookup (addTypes e n ts is c) k = flookup c k := by
  rw [addTypes,lookupUnion]
  cases found : flookup (alistToFmap (newCtors e n ts is)) k with
  | none => rfl
  | some q =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,_⟩ := newOrigin ((bindingOnce fun _ _ _ => newUnique).mp found)
    exact absurd (old _ _ _ rfl) (Nat.not_lt.mpr (Nat.le_add_right _ _))
end

theorem checkTypes.entry {e : AbbrevEnv} : ∀ {ts : List TypeDef} {j : Nat} {t : TypeDef}, checkTypes e ts → ts[j]? = some t →
    (t.2.2.map Prod.fst).Nodup ∧ ∀ k ∈ t.2.2, (∀ a ∈ k.2, astFree t.1 a) ∧ ∀ a ∈ k.2, astNames e a
  | _::_, 0, _, ⟨nd,_,args,_⟩, h => by cases h; exact ⟨nd,args⟩
  | _::_, _+1, _, ⟨_,_,_,_,rest⟩, h => checkTypes.entry rest h

private theorem relIndexed {r : A → B → Prop} {k : Nat → X → A} {h : X → B} : ∀ {xs : List X},
    (∀ pos x, xs[pos]? = some x → r (k pos x) (h x)) → listRel r (xs.mapIdx k) (xs.map h)
  | [], _ => trivial
  | x::xs, all => by
    rw [List.mapIdx_cons]
    exact ⟨all 0 x rfl,relIndexed fun pos y at_ => all (pos + 1) y at_⟩

/-- The constructors at run time agree with the ones in the type environment. -/
theorem builtTypes {e : AbbrevEnv} {d : Ctors} : ∀ {ts is n}, List.length is = List.length ts →
    (∀ k p, (k,p) ∈ newCtors e n ts is → flookup d k = some p) →
    nsAll2 (typeCtor d) (buildTypes n ts) (ctorTypes e ts is)
  | [], [], _, _, _ => by
    rw [buildTypes,ctorTypes]
    · exact relEmpty
    · nofun
  | (xs,_,cs)::ts, i::is, n, len, all => by
    rw [buildTypes,ctorTypes]
    refine (builtTypes (Nat.succ.inj len) fun k p h => all k p ?_).append ?_
    · rw [newCtors]
      exact List.mem_append_right _ h
    · refine relList (q := typeCtor d ()) (revRel (relIndexed fun pos k at_ => ⟨rfl,all _ _ ?_,?_⟩))
      · rw [newCtors]
        obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
        exact List.mem_append_left _ (List.mem_mapIdx.mpr ⟨pos,lt,by rw [eq]⟩)
      · simp only [List.length_map]

section
variable {α : Type u} {s : State α} {e : AbbrevEnv} {ts : List TypeDef} {is : List Nat}

theorem addedKeeps (stamps : consistent s (Lib.listSet is) c) : weakCT (addTypes e s.nextType ts is c) c :=
  fun _ p h => (addedOld fun x id pos eq => (stamps.2 x id pos).1 (domIff.mpr ⟨p,eq ▸ h⟩)).trans h

/-- The new constructors belong to the new datatypes. -/
theorem addedOwner {k p} (h : (k,p) ∈ newCtors e s.nextType ts is) : p.2.2 ∈ is := by
  obtain ⟨_,_,_,_,_,_,_,hi,_,_,rfl⟩ := newOrigin h
  exact List.mem_of_getElem? hi

theorem addedGrows (stamps : consistent s (Lib.listSet is) c) :
    Grows (Lib.listSet is) c (addTypes e s.nextType ts is c) m m where
  ctors := addedKeeps stamps
  keeps := fun i out => funext fun p => propext
    ⟨fun h => (addedCases h).resolve_left fun new => out (addedOwner new),addedKeeps stamps _ _⟩
  fresh := fun i used => by
    obtain ⟨k,p,h,rfl⟩ := idsIff.mp used
    exact (addedCases h).elim (fun new => .inr (addedOwner new)) fun old => .inl (idsIff.mpr ⟨k,p,old,rfl⟩)
  store := extensionRefl m

theorem addedGood (ok : good c) (names : okAbbrev e) (stamps : consistent s (Lib.listSet is) c)
    (nd : is.Nodup) (free : disjoint (Lib.listSet is) (Lib.listSet reservedTypes)) (typed : checkTypes e ts) :
    good (addTypes e s.nextType ts is c) := by
  have known : ∀ {x id pos p} (y at_), flookup c (.typeStamp x id pos) = some p →
      flookup (addTypes e s.nextType ts is c) (.typeStamp y id at_) = flookup c (.typeStamp y id at_) := by
    intro x id pos p y at_ h
    refine addedOld fun _ _ _ eq => ?_
    cases eq
    exact (stamps.2 x id pos).1 (domIff.mpr ⟨p,h⟩)
  have exns : ∀ i, flookup (addTypes e s.nextType ts is c) (.exnStamp i) = flookup c (.exnStamp i) :=
    fun i => addedOld nofun
  obtain ⟨⟨open_,exn,prim,same⟩,bools,exceptions,lists⟩ := ok
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro k p h
    rcases addedCases h with new | old
    · obtain ⟨j,pos,t,i,cn,args,ht,_,hk,_,rfl⟩ := newOrigin new
      have fields := (typed.entry ht).2 _ (List.mem_of_getElem? hk)
      simp only [List.forall_mem_map]
      exact fun a mem => astScoped names a (fields.1 a mem) (fields.2 a mem)
    · exact open_ k p old
  · intro i ns ts' ti h
    exact exn i ns ts' ti (exns i ▸ h)
  · intro _ i pos ns ts' ti h
    rcases addedCases h with new | old
    · exact fun mem => free _ (addedOwner new) (.tail _ (.tail _ mem))
    · exact prim _ i pos ns ts' ti old
  · rintro a ns ts' ti b ms us ⟨ha,hb⟩
    have mixed : ∀ {k k' p q}, (k,p) ∈ newCtors e s.nextType ts is → flookup c k' = some q → p.2.2 = q.2.2 → False :=
      fun new old eq => stamps.1 _ (addedOwner new) (idsIff.mpr ⟨_,_,old,eq.symm⟩)
    rcases addedCases ha with na | oa <;> rcases addedCases hb with nb | ob
    · obtain ⟨j,_,_,_,_,_,_,hi,_,rfl,eq⟩ := newOrigin na
      obtain ⟨l,_,_,_,_,_,_,hl,_,rfl,eq'⟩ := newOrigin nb
      cases eq
      cases eq'
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hi
      obtain rfl := (List.Nodup.getElem?_inj lt nd).mp (hi.trans hl.symm)
      exact rfl
    · exact (mixed na ob rfl).elim
    · exact (mixed nb oa rfl).elim
    · exact same a ns ts' ti b ms us ⟨oa,ob⟩
  · unfold hasBooleans at bools ⊢
    simp only [known _ _ bools.1]
    exact bools
  · unfold hasExceptions at exceptions ⊢
    simp only [exns]
    exact exceptions
  · unfold hasLists at lists ⊢
    simp only [known _ _ lists.1]
    exact lists

theorem typesSound {l} (inv : Invariant s env c m (Lib.listSet is) g) (nd : is.Nodup)
    (free : disjoint (Lib.listSet is) (Lib.listSet reservedTypes))
    (typed : checkTypes (nsAppend (fromList (typeNames ts is)) g.t) ts) (len : List.length is = List.length ts) :
    DecOK (Lib.listSet is) c m env g
      ⟨nsEmpty,ctorTypes (nsAppend (fromList (typeNames ts is)) g.t) ts is,fromList (typeNames ts is)⟩
      (runDec evalOne (.typeD l ts) s env) := by
  simp only [runDec]
  rw [ite_eq_left fun t mem => (typed.entry (List.mem_iff_getElem?.mp mem).choose_spec).1]
  have names := allAppend (okNames ts is) inv.types.2.2
  have grows := addedGrows (m := m) (e := nsAppend (fromList (typeNames ts is)) g.t) (ts := ts) inv.stamps
  have ok := addedGood inv.ctors names inv.stamps nd free typed
  have typedEnv : typeEnv Has (addTypes (nsAppend (fromList (typeNames ts is)) g.t) s.nextType ts is c) m
      ⟨nsEmpty,buildTypes s.nextType ts⟩
      ⟨nsEmpty,ctorTypes (nsAppend (fromList (typeNames ts is)) g.t) ts is,fromList (typeNames ts is)⟩ :=
    ⟨builtTypes len fun _ _ => addedNew,relEmpty⟩
  refine .bound _ m grows typedEnv ⟨okExtend inv.types ⟨allEmpty,okTypes names typed,okNames ts is⟩,ok,⟨nofun,?_⟩,
    appendEnv typedEnv (weakenEnv inv.values grows.ctors grows.store),weakenStore (typeVStable _) inv.store grows.ctors⟩
  intro x id pos
  constructor
  · intro h
    obtain ⟨p,h⟩ := domIff.mp h
    rcases addedCases h with new | old
    · obtain ⟨j,_,_,_,_,_,ht,_,_,eq,_⟩ := newOrigin new
      cases eq
      exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp ht).1 _
    · exact Nat.lt_of_lt_of_le ((inv.stamps.2 x id pos).1 (domIff.mpr ⟨p,old⟩)) (Nat.le_add_right _ _)
  · intro h
    obtain ⟨p,h⟩ := domIff.mp h
    rcases addedCases h with new | old
    · obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := newOrigin new
      cases eq
    · exact (inv.stamps.2 x id pos).2 (domIff.mpr ⟨p,old⟩)
end

theorem exnSound {α : Type u} {s : State α} {l k ts} (inv : Invariant s env c m ids g)
    (free : ∀ t ∈ ts, astFree [] t) (names : ∀ t ∈ ts, astNames g.t t) :
    DecOK ids c m env g ⟨nsEmpty,nsSing k ([],ts.map (astType g.t),Texn_num),nsEmpty⟩
      (runDec evalOne (.exnD l k ts) s env) := by
  simp only [runDec]
  obtain ⟨⟨open_,exn,prim,same⟩,bools,exceptions,lists⟩ := inv.ctors
  have fresh : flookup c (.exnStamp s.nextExn) = none := by
    cases h : flookup c (.exnStamp s.nextExn) with
    | none => rfl
    | some p => exact absurd ((inv.stamps.2 default s.nextExn 0).2 (domIff.mpr ⟨p,h⟩)) (Nat.lt_irrefl _)
  let p : SignatureEntry := ([],ts.map (astType g.t),Texn_num)
  let d : Ctors := fupdate c (.exnStamp s.nextExn,p)
  have look (k) : flookup d k = if .exnStamp s.nextExn = k then some p else flookup c k := by
    by_cases h : Stamp.exnStamp s.nextExn = k <;> simp only [d,flookup_update,h,ite_true,ite_false]
  have cases_ {k q} (h : flookup d k = some q) : (k = .exnStamp s.nextExn ∧ q = p) ∨ flookup c k = some q := by
    rw [look] at h
    split at h
    · next e => cases h; exact .inl ⟨e.symm,rfl⟩
    · exact .inr h
  have keeps : weakCT d c := fun k q h => by
    rw [look,ite_eq_right]
    · exact h
    · intro e
      subst e
      cases fresh.symm.trans h
  have types (x i pos) : flookup d (.typeStamp x i pos) = flookup c (.typeStamp x i pos) := by
    rw [look,ite_eq_right nofun]
  have fields : ∀ t ∈ p.2.1, checkFree 0 [] t := by
    simp only [p,List.forall_mem_map]
    exact fun t ht => astScoped inv.types.2.2 t (free t ht) (names t ht)
  have grows : Grows ids c d m m := {
    ctors := keeps
    keeps := fun i _ => funext fun q => by simp only [signature,types]
    fresh := fun i used => by
      obtain ⟨k,q,h,rfl⟩ := idsIff.mp used
      rcases cases_ h with ⟨_,rfl⟩ | old
      · exact .inl (idsIff.mpr ⟨_,_,exceptions.1,rfl⟩)
      · exact .inl (idsIff.mpr ⟨k,q,old,rfl⟩)
    store := extensionRefl m }
  have isExn : ∀ {k q}, flookup c k = some q → q.2.2 = Texn_num → ∃ i, k = .exnStamp i := by
    intro k q h e
    cases k with
    | exnStamp i => exact ⟨i,rfl⟩
    | typeStamp x i pos => exact absurd (by rw [e]; decide) (prim x i pos _ _ _ h)
  have ok : good d := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
    · intro k q h
      rcases cases_ h with ⟨_,rfl⟩ | old
      · exact fields
      · exact open_ k q old
    · intro i ns us ti h
      rcases cases_ h with ⟨_,e⟩ | old
      · exact ⟨congrArg Prod.fst e,congrArg (fun q : SignatureEntry => q.2.2) e⟩
      · exact exn i ns us ti old
    · intro x i pos ns us ti h
      exact prim x i pos ns us ti (types x i pos ▸ h)
    · rintro a ns us ti b ns' us' ⟨ha,hb⟩
      rcases cases_ ha with ⟨rfl,ea⟩ | oa <;> rcases cases_ hb with ⟨rfl,eb⟩ | ob
      · trivial
      · obtain ⟨i,rfl⟩ := isExn ob (congrArg (fun q : SignatureEntry => q.2.2) ea)
        trivial
      · obtain ⟨i,rfl⟩ := isExn oa (congrArg (fun q : SignatureEntry => q.2.2) eb)
        trivial
      · exact same a ns us ti b ns' us' ⟨oa,ob⟩
    · unfold hasBooleans at bools ⊢
      simp only [types]
      exact bools
    · exact ⟨keeps _ _ exceptions.1,keeps _ _ exceptions.2.1,keeps _ _ exceptions.2.2.1,keeps _ _ exceptions.2.2.2⟩
    · unfold hasLists at lists ⊢
      simp only [types]
      exact lists
  have typed : typeEnv Has d m ⟨nsEmpty,nsSing k (ts.length,.exnStamp s.nextExn)⟩ ⟨nsEmpty,nsSing k p,nsEmpty⟩ :=
    ⟨relSing (q := typeCtor d ()) ⟨by rw [look,ite_eq_left rfl],List.length_map _⟩,relEmpty⟩
  refine .bound d m grows typed ⟨okExtend inv.types ⟨allEmpty,allSing fields,allEmpty⟩,ok,⟨nofun,fun x i pos => ⟨?_,?_⟩⟩,
    appendEnv typed (weakenEnv inv.values keeps (extensionRefl m)),weakenStore (typeVStable _) inv.store keeps⟩
  · intro h
    obtain ⟨q,h⟩ := domIff.mp h
    exact (inv.stamps.2 x i pos).1 (domIff.mpr ⟨q,types x i pos ▸ h⟩)
  · intro h
    obtain ⟨q,h⟩ := domIff.mp h
    rcases cases_ h with ⟨e,_⟩ | old
    · cases e
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt ((inv.stamps.2 x i pos).2 (domIff.mpr ⟨q,old⟩))

end Hol2Lean.CakeML.Ref
