import Hol2Lean.CakeML.Functions

/- CakeML's complete pattern language with its typing rules. Patterns are
   closed under type substitution, including the annotations. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Classical

abbrev Name := Ident MLString MLString

/-- Types as written in the source. Names refer to the abbreviations in scope. -/
inductive AstTy where
  | var (x : MLString)
  | fn (a b : AstTy)
  | tup (ts : List AstTy)
  | app (ts : List AstTy) (name : Name)
  deriving Inhabited

def astFree (xs : List MLString) : AstTy → Prop
  | .var x => x ∈ xs
  | .fn a b => astFree xs a ∧ astFree xs b
  | .tup ts => ∀ t ∈ ts, astFree xs t
  | .app ts _ => ∀ t ∈ ts, astFree xs t

def astNames (e : AbbrevEnv) : AstTy → Prop
  | .var _ => True
  | .fn a b => astNames e a ∧ astNames e b
  | .tup ts => ∀ t ∈ ts, astNames e t
  | .app ts k => Lib.optionCase (nsLookup e k) False (fun p => p.1.length = ts.length) ∧
      ∀ t ∈ ts, astNames e t

noncomputable def astType (e : AbbrevEnv) : AstTy → Ty
  | .var x => .var x
  | .fn a b => Tfn (astType e a) (astType e b)
  | .tup ts => Ttup (ts.map (astType e))
  | .app ts k => Lib.optionCase (nsLookup e k) (Ttup (ts.map (astType e)))
      fun p => substType (alistToFmap (p.1.zip (ts.map (astType e)))) p.2

theorem astInduct {P : AstTy → Prop} (var : ∀ x, P (.var x)) (fn : ∀ a b, P a → P b → P (.fn a b))
    (tup : ∀ ts, (∀ t ∈ ts, P t) → P (.tup ts)) (app : ∀ ts k, (∀ t ∈ ts, P t) → P (.app ts k)) :
    ∀ t, P t :=
  AstTy.rec (motive_2 := fun ts => ∀ t ∈ ts, P t) var fn (fun ts h => tup ts h) (fun ts k h => app ts k h)
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)

theorem lookupZip (xs : List MLString) (ts : List Ty) (len : xs.length = ts.length) {x} (mem : x ∈ xs) :
    ∃ t ∈ ts, flookup (alistToFmap (xs.zip ts)) x = some t := by
  induction xs generalizing ts <;> cases ts <;> simp at len mem
  case cons.cons y ys ih t ts =>
    by_cases e : x = y
    · subst e
      exact ⟨t,.head _,(flookup_eq _ _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨u,hu,found⟩ := ih ts len (mem.resolve_left e)
      exact ⟨u,.tail _ hu,(flookup_eq _ _ _).mpr (.inr ⟨e,(flookup_eq _ _ _).mp found⟩)⟩

theorem substFree {xs : List MLString} {ts : List Ty} {n : Nat} (len : xs.length = ts.length)
    (free : ∀ t ∈ ts, checkFree n [] t) :
    ∀ t, checkFree 0 xs t → checkFree n [] (substType (alistToFmap (xs.zip ts)) t) :=
  tyInduct (P := fun t => checkFree 0 xs t → checkFree n [] (substType (alistToFmap (xs.zip ts)) t))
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

/-- An annotation without type variables denotes a closed type. -/
theorem astClosed {e : AbbrevEnv} (ok : okAbbrev e) :
    ∀ t, astFree [] t → astNames e t → checkFree 0 [] (astType e t) := by
  apply astInduct
  case var => simp [astFree]
  case fn =>
    intro a b ha hb f n
    simp only [astFree,astNames] at f n
    simp [astType,Tfn,checkFree,ha f.1 n.1,hb f.2 n.2]
  case tup =>
    intro ts ih f n
    simp only [astFree,astNames] at f n
    simp only [astType,Ttup,checkFree,List.forall_mem_map]
    exact fun t ht => ih t ht (f t ht) (n t ht)
  case app =>
    intro ts k ih f n
    simp only [astFree,astNames] at f n
    rw [astType]
    cases entry : nsLookup e k with
    | none => simp [entry,Lib.optionCase] at n
    | some p =>
      simp only [entry,Lib.optionCase] at n ⊢
      exact substFree (by simpa using n.1)
        (List.forall_mem_map.mpr fun t ht => ih t ht (f t ht) (n.2 t ht)) _ (ok _ _ entry)

inductive Pat where
  | any
  | var (x : MLString)
  | lit (l : Literal)
  | con (name : Option Name) (ps : List Pat)
  | ref (p : Pat)
  | as (p : Pat) (x : MLString)
  | or (p q : Pat)
  | typed (p : Pat) (t : AstTy)
  deriving Inhabited

mutual
  def patNames : Pat → List MLString
    | .any | .lit _ => []
    | .var x => [x]
    | .con _ ps => patsNames ps
    | .ref p | .typed p _ => patNames p
    | .as p x => patNames p ++ [x]
    | .or p _ => patNames p
  def patsNames : List Pat → List MLString
    | [] => []
    | p::ps => patsNames ps ++ patNames p
end

/-- Floating-point literals have no pattern typing rule. -/
def literalPattern : Literal → Prop
  | .float64 _ => False
  | _ => True

def literalType : Literal → Ty
  | .int _ => Tint | .char _ => Tchar | .str _ => Tstring
  | .word8 _ => Tword8 | .word64 _ => Tword64 | .float64 _ => Tdouble

theorem freeLit (l : Literal) : checkFree 0 [] (literalType l) := by
  cases l <;> simp [literalType,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,checkFree]

mutual
  inductive TypedPat (n : Nat) (g : TypeEnv) : Pat → Ty → Bindings → Prop where
    | any : checkFree n [] t → TypedPat n g .any t []
    | var : checkFree n [] t → TypedPat n g (.var x) t [(x,t)]
    | lit : literalPattern l → TypedPat n g (.lit l) (literalType l) []
    | con : (∀ a ∈ args, checkFree n [] a) → List.length args = List.length names →
        TypedPats n g ps (specialize names args fields) bs →
        nsLookup g.c k = some (names,fields,i) → TypedPat n g (.con (some k) ps) (.app args i) bs
    | tuple : TypedPats n g ps ts bs → TypedPat n g (.con none ps) (Ttup ts) bs
    | ref : TypedPat n g p t bs → TypedPat n g (.ref p) (Tref t) bs
    | as : TypedPat n g p t bs → TypedPat n g (.as p x) t (bs ++ [(x,t)])
    | or : TypedPat n g p t bs → TypedPat n g q t cs → (bs.map Prod.fst).Nodup → List.Perm bs cs →
        TypedPat n g (.or p q) t bs
    | typed : astFree [] a → astNames g.t a → TypedPat n g p (astType g.t a) bs →
        TypedPat n g (.typed p a) (astType g.t a) bs
  inductive TypedPats (n : Nat) (g : TypeEnv) : List Pat → List Ty → Bindings → Prop where
    | nil : TypedPats n g [] [] []
    | cons : TypedPat n g p t bs → TypedPats n g ps ts cs → TypedPats n g (p::ps) (t::ts) (cs ++ bs)
end

variable {n m : Nat} {g : TypeEnv} {p : Pat} {ps : List Pat} {t : Ty} {ts : List Ty} {bs : Bindings}

mutual
  theorem TypedPat.names {p t bs} (h : TypedPat n g p t bs) : bs.map Prod.fst = patNames p :=
    match h with
    | .any _ | .var _ | .lit _ => by simp [patNames]
    | .con _ _ ps _ | .tuple ps => by simpa only [patNames] using ps.names
    | .ref p | .or p .. | .typed _ _ p => by simpa only [patNames] using p.names
    | .as p => by simp [patNames,p.names]
  theorem TypedPats.names {ps ts bs} (h : TypedPats n g ps ts bs) : bs.map Prod.fst = patsNames ps :=
    match h with
    | .nil => by simp [patsNames]
    | .cons p ps => by simp [patsNames,p.names,ps.names]
end

theorem freeMono (h : n ≤ m) : ∀ t, checkFree n [] t → checkFree m [] t :=
  tyInduct (P := fun t => checkFree n [] t → checkFree m [] t)
    (fun _ => by simp [checkFree])
    (fun _ => by simp only [checkFree]; exact (Nat.lt_of_lt_of_le · h))
    (fun ts ih i => by simp only [checkFree]; exact fun free t mem => ih t mem (free t mem))

mutual
  theorem TypedPat.free {p t bs} (h : TypedPat n g p t bs) (ok : okAbbrev g.t) :
      checkFree n [] t ∧ ∀ b ∈ bs, checkFree n [] b.2 :=
    match h with
    | .any f => ⟨f,by simp⟩
    | .var f => ⟨f,by simpa⟩
    | .lit _ => ⟨freeMono (Nat.zero_le n) _ (freeLit _),by simp⟩
    | .con f _ ps _ => ⟨by simpa only [checkFree] using f,(ps.free ok).2⟩
    | .tuple ps => ⟨by simpa only [Ttup,checkFree] using (ps.free ok).1,(ps.free ok).2⟩
    | .ref p => ⟨by simpa [Tref,checkFree] using (p.free ok).1,(p.free ok).2⟩
    | .as p => ⟨(p.free ok).1,fun b hb => (List.mem_append.mp hb).elim ((p.free ok).2 b)
        fun e => List.mem_singleton.mp e ▸ (p.free ok).1⟩
    | .or p .. => p.free ok
    | .typed f names p => ⟨freeMono (Nat.zero_le n) _ (astClosed ok _ f names),(p.free ok).2⟩
  theorem TypedPats.free {ps ts bs} (h : TypedPats n g ps ts bs) (ok : okAbbrev g.t) :
      (∀ t ∈ ts, checkFree n [] t) ∧ ∀ b ∈ bs, checkFree n [] b.2 :=
    match h with
    | .nil => by simp
    | .cons p ps => ⟨List.forall_mem_cons.mpr ⟨(p.free ok).1,(ps.free ok).1⟩,fun b hb =>
      (List.mem_append.mp hb).elim ((ps.free ok).2 b) ((p.free ok).2 b)⟩
end

mutual
  theorem TypedPat.mono {p t bs} (h : TypedPat n g p t bs) (le : n ≤ m) : TypedPat m g p t bs :=
    match h with
    | .any f => .any (freeMono le _ f)
    | .var f => .var (freeMono le _ f)
    | .lit l => .lit l
    | .con f len ps entry => .con (fun a ha => freeMono le a (f a ha)) len (ps.mono le) entry
    | .tuple ps => .tuple (ps.mono le)
    | .ref p => .ref (p.mono le)
    | .as p => .as (p.mono le)
    | .or p q nd same => .or (p.mono le) (q.mono le) nd same
    | .typed f names p => .typed f names (p.mono le)
  theorem TypedPats.mono {ps ts bs} (h : TypedPats n g ps ts bs) (le : n ≤ m) : TypedPats m g ps ts bs :=
    match h with
    | .nil => .nil
    | .cons p ps => .cons (p.mono le) (ps.mono le)
end

theorem TypedPats.length {ps ts bs} (h : TypedPats n g ps ts bs) : ps.length = ts.length :=
  match h with
  | .nil => rfl
  | .cons _ ps => congrArg Nat.succ ps.length

end Hol2Lean.CakeML.Ref
