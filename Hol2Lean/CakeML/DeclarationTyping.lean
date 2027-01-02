import Hol2Lean.CakeML.Declarations
import Hol2Lean.CakeML.Expansion

/- CakeML's typing rules for declarations. The proposition `x` turns on the
   checks for principal types. They restrict which programs are accepted
   and play no part in soundness. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString alistToFmap)
open Candle.Faithful

def addTvs (n : Nat) (bs : Bindings) : List (MLString × Nat × Ty) := bs.map fun b => (b.1,n,b.2)

/-- The type `p` is an instance of the polymorphic type `q`. -/
def schemeInst (p q : Nat × Ty) : Prop :=
  ∃ args, List.length args = q.1 ∧ checkFree q.1 [] q.2 ∧ (∀ t ∈ args, checkFree p.1 [] t) ∧
    instantiate 0 args q.2 = p.2

/-- At most one way to type the variables of a pattern. -/
def determined (g : TypeEnv) (d : Context) (p : Pat) (e : Expr) : Prop :=
  ∀ t bs u cs, TypedPat 0 g p t bs ∧ Typed g d e t ∧ TypedPat 0 g p u cs ∧ Typed g d e u → bs = cs

def liftTypes (m : MLString) (g : TypeEnv) : TypeEnv := ⟨nsLift m g.v,nsLift m g.c,nsLift m g.t⟩

/-- Every constructor of a group of datatypes is well formed. -/
def checkTypes (e : AbbrevEnv) : List TypeDef → Prop
  | [] => True
  | (xs,name,cs)::ts => (cs.map Prod.fst).Nodup ∧ xs.Nodup ∧
    (∀ c ∈ cs, (∀ t ∈ c.2, astFree xs t) ∧ ∀ t ∈ c.2, astNames e t) ∧
    name ∉ ts.map (fun t => t.2.1) ∧ checkTypes e ts

/-- The types of the new constructors. As in HOL4, parameters, names and
    numbers can have any type. -/
noncomputable def ctorTypes {C E B D A : Type _} (e : AbbrevEnv) :
    List (C × E × List (B × List AstTy)) → List D → NS A B (C × List Ty × D)
  | (xs,_,cs)::ts, i::is =>
    nsAppend (ctorTypes e ts is) (fromList (cs.map fun c => (c.1,xs,c.2.map (astType e),i)).reverse)
  | _, _ => fromList []

/-- The type names that a group of datatypes defines, with their numbers. -/
def typeNames (ts : List TypeDef) (is : List Nat) : List (MLString × List MLString × Ty) :=
  List.zipWith (fun t i => (t.2.1,t.1,.app (t.1.map .var) i)) ts is

def disjoint (s t : A → Prop) : Prop := ∀ x, s x → ¬t x

def emptyTypes : TypeEnv := ⟨nsEmpty,nsEmpty,nsEmpty⟩

/-- The types that a new group of datatypes may not use. -/
def reservedTypes : List Nat := Tlist_num :: Tbool_num :: primitiveTypes

mutual
  /-- The set lists the numbers of the datatypes that the declaration defines. -/
  inductive TypedDec (x : Prop) : TypeEnv → Dec → (Nat → Prop) → TypeEnv → Prop where
    | poly : isValue e → (patNames p).Nodup → TypedPat n g p t bs → Typed g (bindTvar n .empty) e t →
        (x → ∀ m cs u, TypedPat m g p u cs ∧ Typed g (bindTvar m .empty) e u →
          listRel schemeInst ((addTvs m cs).map Prod.snd) ((addTvs n bs).map Prod.snd)) →
        TypedDec x g (.letD l p e) Lib.empty ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩
    | mono : (x → ¬isValue e ∧ determined g .empty p e) → (patNames p).Nodup → TypedPat 0 g p t bs →
        Typed g .empty e t → TypedDec x g (.letD l p e) Lib.empty ⟨fromList (addTvs 0 bs),nsEmpty,nsEmpty⟩
    | letrecD : TypedFuns g (bindVars 0 bs (bindTvar n .empty)) fs bs →
        (x → ∀ m cs, TypedFuns g (bindVars 0 cs (bindTvar m .empty)) fs cs →
          listRel schemeInst ((addTvs m cs).map Prod.snd) ((addTvs n bs).map Prod.snd)) →
        TypedDec x g (.letrecD l fs) Lib.empty ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩
    | typeD : is.Nodup → disjoint (Lib.listSet is) (Lib.listSet reservedTypes) →
        checkTypes (nsAppend (fromList (typeNames ts is)) g.t) ts → List.length is = List.length ts →
        TypedDec x g (.typeD l ts) (Lib.listSet is)
          ⟨nsEmpty,ctorTypes (nsAppend (fromList (typeNames ts is)) g.t) ts is,fromList (typeNames ts is)⟩
    | abbrevD : astFree xs t → astNames g.t t → xs.Nodup →
        TypedDec x g (.abbrevD l xs k t) Lib.empty ⟨nsEmpty,nsEmpty,nsSing k (xs,astType g.t t)⟩
    | exnD : (∀ t ∈ ts, astFree [] t) → (∀ t ∈ ts, astNames g.t t) →
        TypedDec x g (.exnD l k ts) Lib.empty ⟨nsEmpty,nsSing k ([],ts.map (astType g.t),Texn_num),nsEmpty⟩
    | openD : openTypes path g = some o → TypedDec x g (.openD l path) Lib.empty o
    | modD : TypedDecs x g ds is o → TypedDec x g (.modD m ds) is (liftTypes m o)
    | localD : TypedDecs x g inner is o → TypedDecs x (extendTypes o g) outer js u → disjoint is js →
        TypedDec x g (.localD inner outer) (Lib.union is js) u
  inductive TypedDecs (x : Prop) : TypeEnv → List Dec → (Nat → Prop) → TypeEnv → Prop where
    | nil : TypedDecs x g [] Lib.empty emptyTypes
    | cons : TypedDec x g d is o → TypedDecs x (extendTypes o g) ds js u → disjoint is js →
        TypedDecs x g (d::ds) (Lib.union is js) (extendTypes u o)
end

/- Facts about namespaces whose condition does not look at the name. -/
section
variable {M N A B V : Type _} {P : V → Prop} {q : A → B → Prop}

theorem lookupMem {l : List (A × B)} {a b} (h : Lib.lookup l a = some b) : (a,b) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rw [Lib.lookup] at h
    split at h
    · next e => cases h; subst e; exact .head _
    · exact .tail _ (ih h)

theorem lookupEmpty (i : Ident M N) : nsLookup (nsEmpty : NS M N V) i = none := by
  cases i <;> rfl

theorem allEmpty {r : Ident M N → V → Prop} : nsAll r nsEmpty := fun i v h => by
  rw [lookupEmpty] at h
  cases h

theorem allList {l : List (N × V)} (h : ∀ p ∈ l, P p.2) : nsAll (fun _ : Ident M N => P) (fromList l) := by
  intro i v found
  cases i with
  | short n => exact h _ (lookupMem found)
  | long m i => cases found

theorem allSing {n : N} {v : V} (h : P v) : nsAll (fun _ : Ident M N => P) (nsSing n v) :=
  allList (l := [(n,v)]) (fun _ m => (List.mem_singleton.mp m) ▸ h)

theorem allAppend {s t : NS M N V} (a : nsAll (fun _ => P) s) (b : nsAll (fun _ => P) t) :
    nsAll (fun _ => P) (nsAppend s t) :=
  fun i v h => (appendSome h).elim (a i v) (b i v)

theorem allLift {s : NS M N V} (m : M) (a : nsAll (fun _ => P) s) : nsAll (fun _ => P) (nsLift m s) := by
  intro i v found
  cases i with
  | short n => cases found
  | long k i =>
    simp only [nsLift,nsLookup,Lib.lookup] at found
    split at found
    · exact a i v found
    · cases found

theorem emptyAppend (s : NS M N V) : nsAppend nsEmpty s = s := by cases s; rfl
theorem appendAssoc (s t u : NS M N V) : nsAppend (nsAppend s t) u = nsAppend s (nsAppend t u) := by
  cases s; cases t; cases u
  simp [nsAppend,List.append_assoc]

private theorem emptyMod (p : List M) : nsLookupMod (nsEmpty : NS M N V) p = none ↔ p ≠ [] := by
  cases p <;> simp [nsEmpty,nsLookupMod,Lib.lookup,Lib.optionCase]

theorem relEmpty {r : Ident M N → A → B → Prop} : nsAll2 r nsEmpty nsEmpty := by
  refine ⟨⟨fun i a h => ?_,fun p h => (emptyMod p).mpr ((emptyMod p).mp h)⟩,
    ⟨fun i a h => ?_,fun p h => (emptyMod p).mpr ((emptyMod p).mp h)⟩⟩ <;> (rw [lookupEmpty] at h; cases h)

private theorem subBind {r : Ident M N → A → B → Prop} {s : NS M N A} {t : NS M N B} {n a b}
    (h : nsSub r s t) (ab : r (.short n) a b) : nsSub r (nsBind n a s) (nsBind n b t) := by
  obtain ⟨xs,ms⟩ := s
  obtain ⟨ys,ns⟩ := t
  refine ⟨fun i v found => ?_,fun p => ?_⟩
  · cases i with
    | short k =>
      simp only [nsBind,nsLookup,Lib.lookup] at found ⊢
      split at found
      · next e => cases found; subst e; exact ⟨b,by simp,ab⟩
      · next ne => simpa [ne,nsLookup] using h.1 (.short k) v found
    | long m i => simpa [nsBind,nsLookup] using h.1 (.long m i) v found
  · cases p with
    | nil => simp [nsBind,nsLookupMod]
    | cons m p => simpa [nsBind,nsLookupMod] using h.2 (m::p)

theorem relBind {r : Ident M N → A → B → Prop} {s : NS M N A} {t : NS M N B} {n a b}
    (h : nsAll2 r s t) (ab : r (.short n) a b) : nsAll2 r (nsBind n a s) (nsBind n b t) :=
  ⟨subBind h.1 ab,subBind h.2 ab⟩

theorem relList {xs : List (N × A)} {ys : List (N × B)} (h : listRel (fun x y => x.1 = y.1 ∧ q x.2 y.2) xs ys) :
    nsAll2 (fun _ : Ident M N => q) (fromList xs) (fromList ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact relEmpty
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨n,a⟩ := x
      obtain ⟨k,b⟩ := y
      obtain ⟨⟨e,ab⟩,rest⟩ := h
      cases e
      exact relBind (ih rest) ab

theorem relSing {n : N} {a : A} {b : B} (ab : q a b) :
    nsAll2 (fun _ : Ident M N => q) (nsSing n a) (nsSing n b) := relBind relEmpty ab

private theorem subLift {s : NS M N A} {t : NS M N B} (m : M) (h : nsSub (fun _ => q) s t) :
    nsSub (fun _ => q) (nsLift m s) (nsLift m t) := by
  refine ⟨fun i v found => ?_,fun p => ?_⟩
  · cases i with
    | short n => cases found
    | long k i =>
      simp only [nsLift,nsLookup,Lib.lookup] at found ⊢
      split at found
      · next e => simpa [e,Lib.optionCase] using h.1 i v found
      · cases found
  · cases p with
    | nil => simp [nsLift,nsLookupMod]
    | cons k p =>
      simp only [nsLift,nsLookupMod,Lib.lookup]
      split
      · exact h.2 p
      · exact fun _ => rfl

theorem relLift {s : NS M N A} {t : NS M N B} (m : M) (h : nsAll2 (fun _ => q) s t) :
    nsAll2 (fun _ => q) (nsLift m s) (nsLift m t) := ⟨subLift m h.1,subLift m h.2⟩
end

/- The type environments of declarations contain no unbound variables. -/

/-- Substituting for the parameters of an abbreviation leaves at most the
    variables of the arguments. -/
theorem substVars {xs ys : List MLString} {ts : List Ty} {n : Nat} (len : xs.length = ts.length)
    (free : ∀ t ∈ ts, checkFree n ys t) :
    ∀ t, checkFree 0 xs t → checkFree n ys (substType (alistToFmap (xs.zip ts)) t) :=
  tyInduct (P := fun t => checkFree 0 xs t → checkFree n ys (substType (alistToFmap (xs.zip ts)) t))
    (fun x h => by
      rw [checkFree] at h
      obtain ⟨t,ht,e⟩ := lookupZip xs ts len h
      rw [substType,e]
      exact free t ht)
    (fun _ h => by simp [checkFree] at h)
    (fun us ih i h => by
      rw [checkFree] at h
      simp only [substType,checkFree,List.forall_mem_map]
      exact fun t ht => ih t ht (h t ht))

theorem astScoped {e : AbbrevEnv} (ok : okAbbrev e) {xs : List MLString} :
    ∀ t, astFree xs t → astNames e t → checkFree 0 xs (astType e t) := by
  apply astInduct
  case var => intro x h _; simpa only [astType,checkFree,astFree] using h
  case fn =>
    intro a b ha hb f n
    simp only [astFree,astNames] at f n
    simp only [astType,Tfn,checkFree,List.forall_mem_cons]
    exact ⟨ha f.1 n.1,hb f.2 n.2,nofun⟩
  case tup =>
    intro ts ih f n
    simp only [astFree,astNames] at f n
    simp only [astType,Ttup,checkFree,List.forall_mem_map]
    exact fun t ht => ih t ht (f t ht) (n t ht)
  case app =>
    intro ts k ih f n
    simp only [astFree,astNames] at f n
    obtain ⟨entry,n⟩ := n
    rw [astType]
    cases found : nsLookup e k with
    | none => simp [found,Lib.optionCase] at entry
    | some p =>
      simp only [found,Lib.optionCase] at entry ⊢
      refine substVars (by simpa only [List.length_map] using entry) ?_ _ (ok _ _ found)
      simp only [List.forall_mem_map]
      exact fun t ht => ih t ht (f t ht) (n t ht)

theorem okEmpty : okEnv emptyTypes := ⟨allEmpty,allEmpty,allEmpty⟩

theorem okLift {g : TypeEnv} (ok : okEnv g) (m : MLString) : okEnv (liftTypes m g) :=
  ⟨allLift m ok.1,allLift m ok.2.1,allLift m ok.2.2⟩

theorem okTvs {n : Nat} {bs : Bindings} (free : ∀ b ∈ bs, checkFree n [] b.2) :
    okEnv ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩ :=
  ⟨allList (by simpa only [addTvs,List.forall_mem_map] using free),allEmpty,allEmpty⟩

theorem okNames (ts : List TypeDef) (is : List Nat) :
    okAbbrev (fromList (typeNames ts is) : AbbrevEnv) := by
  refine allList fun p mem => ?_
  obtain ⟨k,h,rfl⟩ := List.getElem_of_mem mem
  simp [typeNames,checkFree]

theorem okTypes {e : AbbrevEnv} (ok : okAbbrev e) :
    ∀ {ts} {is : List Nat}, checkTypes e ts → okCtors (ctorTypes e ts is : CtorEnv)
  | [], _, _ => by rw [ctorTypes]; exact allEmpty; nofun
  | _::_, [], _ => by rw [ctorTypes]; exact allEmpty; nofun
  | (xs,_,cs)::ts, i::is, ⟨_,_,args,_,rest⟩ => by
    rw [ctorTypes]
    refine allAppend (okTypes ok rest) (allList ?_)
    simp only [List.mem_reverse,List.forall_mem_map]
    exact fun c mem t ht => astScoped ok t ((args c mem).1 t ht) ((args c mem).2 t ht)

theorem funsFree {g d fs bs} (h : TypedFuns g d fs bs) : ∀ b ∈ bs, checkFree (numTvs d) [] b.2 := by
  induction bs generalizing fs with
  | nil => nofun
  | cons b bs ih =>
    cases h with
    | cons free _ rest _ => exact List.forall_mem_cons.mpr ⟨free,ih rest⟩

theorem countVars (bs : Bindings) (n : Nat) : numTvs (bindVars 0 bs (bindTvar n .empty)) = n := by
  have count : ∀ bs : Bindings, ∀ d, numTvs (bindVars 0 bs d) = numTvs d := by
    intro bs
    induction bs <;> simp_all [bindVars,numTvs]
  rw [count]
  unfold bindTvar
  split <;> simp_all [numTvs]

mutual
  theorem TypedDec.ok {x g d is o} (h : TypedDec x g d is o) (ok : okEnv g) : okEnv o :=
    match h with
    | .poly _ _ p _ _ => okTvs (p.free ok.2.2).2
    | .mono _ _ p _ => okTvs (p.free ok.2.2).2
    | .letrecD fs _ => okTvs fun b mem => by simpa only [countVars] using funsFree fs b mem
    | .typeD (ts := ts) (is := is) _ _ typed _ =>
      have names := allAppend (okNames ts is) ok.2.2
      ⟨allEmpty,okTypes names typed,okNames ts is⟩
    | .abbrevD free names _ => ⟨allEmpty,allEmpty,allSing (astScoped ok.2.2 _ free names)⟩
    | .exnD free names => ⟨allEmpty,allSing (by
        simp only [List.forall_mem_map]
        exact fun t ht => astScoped ok.2.2 t (free t ht) (names t ht)),allEmpty⟩
    | .openD entry => okOpen ok entry
    | .modD ds => okLift (ds.ok ok) _
    | .localD inner outer _ => outer.ok (okExtend ok (inner.ok ok))
  theorem TypedDecs.ok {x g ds is o} (h : TypedDecs x g ds is o) (ok : okEnv g) : okEnv o :=
    match h with
    | .nil => okEmpty
    | .cons d ds _ => okExtend (d.ok ok) (ds.ok (okExtend ok (d.ok ok)))
end

end Hol2Lean.CakeML.Ref
