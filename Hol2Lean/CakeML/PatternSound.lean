import Hol2Lean.CakeML.Booleans

/- A well-typed pattern either misses or binds well-typed values. It never
   reports a type error. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store Source.Facts

variable {g : TypeEnv} {d : Context} {c : Ctors} {m f : StoreTypes} {env : Env} {n : Nat}
  {t : Ty} {ts : List Ty} {args : List Ty} {i : Nat}

/-- A closed value keeps its type below any number of type binders. -/
theorem more {v : Value staticModel.Expr} (h : Has 0 c m v t) : Has n c m v t :=
  weakenValue (S := staticModel) h (.inr ⟨rfl,withWeakening.expansion⟩) (fun _ _ => id) (fun _ _ => id)

theorem conCanonical {v : Value staticModel.Expr} {own names fields} (ok : ctOK c)
    (entry : flookup c own = some (names,fields,i)) (h : Has n c m v (.app args i)) :
    ∃ tag vs ns fs, (v : Val) = (.con (some tag) vs : Val) ∧ flookup c tag = some (ns,fs,i) ∧ sameType own tag ∧
      listRel (Has n c m) vs (specialize ns args fs) := by
  have prim : i ∈ primitiveTypes → i = Texn_num := fun mem => by
    cases own with
    | typeStamp => exact (ok.2.2.1 _ _ _ _ _ _ entry mem).elim
    | exnStamp => exact (ok.2.1 _ _ _ _ entry).2
  generalize eq : Ty.app args i = t at h
  cases unroll h
  case con r =>
    obtain ⟨rfl,rfl⟩ := Ty.app.inj eq
    exact ⟨_,_,_,_,rfl,r.2.2.2,ok.2.2.2 _ _ _ _ _ _ _ ⟨entry,r.2.2.2⟩,r.2.2.1⟩
  case recclosure r =>
    obtain ⟨a,b,e,_⟩ := Functions.shape (X := expressions) r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
    obtain ⟨_,rfl⟩ := Ty.app.inj (eq.trans e)
    exact absurd (prim (by decide)) (by decide)
  all_goals
    obtain ⟨_,rfl⟩ := Ty.app.inj eq
    exact absurd (prim (by decide)) (by decide)

theorem tupleCanonical {v : Value staticModel.Expr} (ok : ctOK c) (h : Has n c m v (Ttup ts)) :
    ∃ vs, (v : Val) = (.con none vs : Val) ∧ listRel (Has n c m) vs ts := by
  generalize eq : Ttup ts = t at h
  cases unroll h
  case tuple r =>
    obtain ⟨rfl,_⟩ := Ty.app.inj eq
    exact ⟨_,rfl,r⟩
  case con tag _ r =>
    obtain ⟨_,rfl⟩ := Ty.app.inj eq
    cases tag with
    | typeStamp => exact (ok.2.2.1 _ _ _ _ _ _ r.2.2.2 (by decide)).elim
    | exnStamp => exact absurd (ok.2.1 _ _ _ _ r.2.2.2).2 (by decide)
  case recclosure r =>
    obtain ⟨a,b,e,_⟩ := Functions.shape (X := expressions) r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
    exact absurd (Ty.app.inj (eq.trans e)).2 (by decide)
  all_goals exact absurd (Ty.app.inj eq).2 (by decide)

theorem literalCanonical {v : Value staticModel.Expr} {l : Literal} (ok : ctOK c)
    (h : Has n c m v (literalType l)) : ∃ r, (v : Val) = (.lit r : Val) ∧ litSame l r := by
  cases l <;>
    cases canonical (X := expressions) h ok
      (by simp only [literalType,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,Primitive]; decide) <;>
    exact ⟨_,rfl,trivial⟩

def Bound (n : Nat) (c : Ctors) (m : StoreTypes) : Binds Val → Bindings → Prop :=
  listRel fun p q => p.1 = q.1 ∧ Has n c m p.2 q.2

theorem relAppend {r : A → B → Prop} {xs' ys'} (tail : listRel r xs' ys') :
    ∀ {xs ys}, listRel r xs ys → listRel r (xs ++ xs') (ys ++ ys')
  | [], [], _ => tail
  | _::_, _::_, h => ⟨h.1,relAppend tail h.2⟩
  | [], _::_, h | _::_, [], h => False.elim h

theorem Bound.find {b : Binds Val} {bs : Bindings} (h : Bound n c m b bs) (nd : (bs.map Prod.fst).Nodup)
    {x t} (mem : (x,t) ∈ bs) : ∃ v, search x b = some v ∧ Has n c m v t := by
  induction b generalizing bs <;> cases bs <;> simp only [Bound,listRel] at h
  case nil.nil => cases mem
  case cons.cons b _ ih q bs =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨b.2,by simp [search,h.1.1],h.1.2⟩
    · have ne : b.1 ≠ x := fun e => nd.1 (h.1.1 ▸ e ▸ List.mem_map_of_mem tail)
      simpa [search,ne] using ih h.2 nd.2 tail

theorem Bound.reorder {b : Binds Val} {bs cs : Bindings} (h : Bound n c m b cs)
    (nd : (bs.map Prod.fst).Nodup) (same : bs.Perm cs) :
    Bound n c m (Ref.reorder (bs.map Prod.fst) b) bs := by
  have found : ∀ q ∈ bs, ∃ v, search q.1 b = some v ∧ Has n c m v q.2 := fun q hq =>
    h.find ((same.map _).nodup_iff.mp nd) (same.mem_iff.mp hq)
  clear nd same h
  induction bs
  case nil => trivial
  case cons q bs ih =>
    obtain ⟨v,hv,typed⟩ := found q (.head _)
    exact ⟨⟨rfl,by simpa only [hv,the] using typed⟩,ih fun q hq => found q (.tail _ hq)⟩

def Fits (out : Match (Binds Val)) (R : Binds Val → Prop) : Prop := out = .miss ∨ ∃ b, out = .hit b ∧ R b

variable {e : Names (Nat × Stamp)} {s : Memory Val}

mutual
theorem TypedPat.sound {p t bs} (h : TypedPat n g p t bs) (ok : ctOK c) (he : nsAll2 (typeCtor c) e g.c)
    (hs : StoreOK c s m) {v : Val} {b : Binds Val} {tb : Bindings} (hv : Has n c m v t) (hb : Bound n c m b tb) :
    Fits (pmatch e s p v b) (Bound n c m · (bs ++ tb)) :=
  match h with
  | .any _ => .inr ⟨b,by rw [pmatch],hb⟩
  | .var (x := x) (t := t) _ =>
    .inr ⟨_,by rw [pmatch],show Bound n c m ((x,v)::b) ((x,t)::tb) from ⟨⟨rfl,hv⟩,hb⟩⟩
  | .lit _ => by
    obtain ⟨r,rfl,same⟩ := literalCanonical ok hv
    rw [pmatch,litCompareEq]
    simp only [Lib.cond,same,ite_true]
    split
    · exact .inr ⟨b,rfl,hb⟩
    · exact .inl rfl
    · rename_i bad
      split at bad <;> cases bad
  | .con _ _ ps entry => by
    obtain ⟨⟨size,own⟩,found,sig,arity⟩ := he.2.1 _ _ entry
    obtain ⟨tag,vs,ns,fs,rfl,sig',same,rel⟩ := conCanonical ok sig hv
    have len : List.length _ = size := ps.length.trans (by simpa [specialize] using arity)
    rw [pmatch,resolveEq,found]
    simp only [same,len,and_self,ite_true]
    split
    · subst tag
      cases Option.some.inj (sig.symm.trans sig')
      have count : List.length (vs : List Val) = size :=
        (relLength rel).trans (by simpa [specialize] using arity)
      rw [ite_eq_left count]
      exact ps.sound ok he hs rel hb
    · exact .inl rfl
  | .tuple (ps := qs) ps => by
    obtain ⟨vs,rfl,rel⟩ := tupleCanonical ok hv
    have len : qs.length = List.length (vs : List Val) := ps.length.trans (relLength rel).symm
    rw [pmatch,ite_eq_left len]
    exact ps.sound ok he hs rel hb
  | .ref p => by
    obtain ⟨k,(same : v = (.loc True k : Val)),hk⟩ := location hv ok
    subst same
    obtain ⟨w,hw,typed⟩ := type_s_reference staticModel c s m k _ ⟨hs,hk⟩
    rw [pmatch]
    erw [hw]
    exact p.sound ok he hs (more typed) hb
  | .as (t := t) (x := x) p => by
    rw [pmatch]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      p.sound ok he hs hv (b := (x,v)::b) (tb := (x,t)::tb) ⟨⟨rfl,hv⟩,hb⟩
  | .or p q nd same => by
    have perm : List.Perm (patNames _) (patNames _) := p.names ▸ q.names ▸ same.map Prod.fst
    have left := p.sound ok he hs hv hb
    have right := q.sound ok he hs hv (b := []) (tb := []) trivial
    rw [pmatch,ite_eq_left perm]
    rcases left with l | ⟨x,l,hx⟩ <;> rcases right with r | ⟨y,r,hy⟩ <;> rw [l,r]
    · exact .inl rfl
    · rw [List.append_nil] at hy
      exact .inr ⟨_,rfl,relAppend hb (p.names ▸ hy.reorder nd same)⟩
    · exact .inr ⟨x,rfl,hx⟩
    · exact .inr ⟨x,rfl,hx⟩
  | .typed _ _ p => by
    rw [pmatch]
    exact p.sound ok he hs hv hb

theorem TypedPats.sound {ps ts bs} (h : TypedPats n g ps ts bs) (ok : ctOK c) (he : nsAll2 (typeCtor c) e g.c)
    (hs : StoreOK c s m) {vs : List Val} {b : Binds Val} {tb : Bindings} (hv : listRel (Has n c m) vs ts)
    (hb : Bound n c m b tb) : Fits (pmatchList e s ps vs b) (Bound n c m · (bs ++ tb)) :=
  match h, vs with
  | .nil, [] => .inr ⟨b,by rw [pmatchList],hb⟩
  | .nil, _::_ | .cons .., [] => hv.elim
  | .cons p ps, _::_ => by
    rw [pmatchList]
    rcases p.sound ok he hs hv.1 hb with l | ⟨x,l,hx⟩ <;> rw [l]
    · rcases ps.sound ok he hs hv.2 hb with r | ⟨y,r,_⟩ <;> rw [r] <;> exact .inl rfl
    · simpa only [List.append_assoc] using ps.sound ok he hs hv.2 hx
end

theorem canMatchSound {ps : List Pat} (typed : ∀ p ∈ ps, ∃ bs, TypedPat n g p t bs) (ok : ctOK c)
    (he : nsAll2 (typeCtor c) e g.c) (hs : StoreOK c s m) {v : Val} (hv : Has n c m v t) :
    canMatch e s ps v := by
  intro p hp
  obtain ⟨bs,h⟩ := typed p hp
  rcases h.sound ok he hs hv (b := []) (tb := []) trivial with r | ⟨_,r,_⟩ <;> rw [r] <;> rfl

theorem Matches.binds (h : Matches c m env g d) {b : Binds Val} {bs : Bindings} (hb : Bound n c m b bs) :
    Matches c m (extend b env) g (bindVars n bs d) := by
  induction b generalizing bs <;> cases bs <;> simp only [Bound,listRel] at hb
  case nil.nil =>
    have same : extend [] env = env := by rcases env with ⟨⟨_,_⟩,_⟩; rfl
    rw [same]
    exact h
  case cons.cons p b ih q bs =>
    have step : extend (p::b) env = {extend b env with v := nsBind p.1 p.2 (extend b env).v} := by
      rcases env with ⟨⟨_,_⟩,_⟩; rfl
    obtain ⟨⟨name,typed⟩,rest⟩ := hb
    rw [step,name]
    have tail := ih rest
    exact ⟨tail.1,bindSub tail.2.1 typed,bindSub tail.2.2 typed⟩

end Hol2Lean.CakeML.Ref
