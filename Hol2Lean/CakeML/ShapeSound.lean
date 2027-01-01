import Hol2Lean.CakeML.PatternSound

/- Every well-typed value has the shapes that its type promises. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store Source.Facts

variable {g : TypeEnv} {c : Ctors} {m : StoreTypes} {n : Nat} {t : Ty}

theorem listFields (t : Ty) : specialize [lit "'a"] [t] [.var (lit "'a"), Tlist (.var (lit "'a"))] = [t,Tlist t] := by
  simp [specialize,Tlist,substType,fupdateList,flookup_update,Lib.optionCase]

theorem listCanonical (ok : ctOK c) (lists : hasLists c) (v : Val) (h : Has n c m v (Tlist t)) :
    ∃ vs, toList v = some vs ∧ ∀ w ∈ vs, Has n c m w t := by
  have ⟨nilOK,consOK,others⟩ := lists
  obtain ⟨tag,vs,ns,fs,same,entry,family,rel⟩ := conCanonical ok nilOK h
  change v = .con (some tag) vs at same
  cases tag <;> simp only [sameType] at family
  subst family
  rename_i x p
  by_cases y : (x,p) = (lit "::",1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
    obtain ⟨rfl,rfl⟩ : ns = [lit "'a"] ∧ fs = [.var (lit "'a"),Tlist (.var (lit "'a"))] := by
      simpa using entry.symm.trans consOK
    erw [listFields] at rel
    obtain _ | ⟨head,_ | ⟨tail,_ | _⟩⟩ := vs <;> simp only [listRel,and_false] at rel
    have smaller : sizeOf tail < sizeOf v := by rw [same]; simp; omega
    obtain ⟨ws,hw,typed⟩ := listCanonical ok lists tail rel.2.1
    exact ⟨head::ws,by rw [same,toList]; simp [hw],List.forall_mem_cons.mpr ⟨rel.1,typed⟩⟩
  by_cases z : (x,p) = (lit "[]",0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    obtain ⟨rfl,rfl⟩ : ns = [lit "'a"] ∧ fs = [] := by simpa using entry.symm.trans nilOK
    cases vs with
    | nil => exact ⟨[],by rw [same,toList]; simp,nofun⟩
    | cons => exact rel.elim
  exact absurd (entry.symm.trans (others x p ⟨y,z⟩)) nofun
termination_by sizeOf v

theorem primSound (ok : ctOK c) (bools : hasBooleans c) (p : Prim) {v : Value staticModel.Expr} (h : Has n c m v (primType p)) :
    checkPrim (E := Expr) p v := by
  cases p
  case bool =>
    obtain ⟨b,eq⟩ := boolCanonical ok bools h
    exact Option.isSome_iff_exists.mpr ⟨b,eq⟩
  case word size =>
    cases size <;>
      cases canonical (X := expressions) h ok (by simp only [primType,Tword8,Tword64,Primitive]; decide) <;> trivial
  all_goals
    cases canonical (X := expressions) h ok
      (by simp only [primType,Tint,Tchar,Tstring,Tdouble,Primitive]; decide) <;> trivial

variable {e : Names (Nat × Stamp)}

theorem wildcards (s : Memory Val) (b) : ∀ vs : List Val, pmatchList e s (List.replicate vs.length .any) vs b = .hit b
  | [] => by rw [List.length_nil,List.replicate_zero,pmatchList]
  | v::vs => by
    rw [List.length_cons,List.replicate_succ,pmatchList,pmatch]
    exact wildcards s b vs

/-- The pattern built by the check has the arity that the pattern in the
    typing rule has. Wildcards never read the store. -/
theorem conSound (ok : ctOK c) (he : nsAll2 (typeCtor c) e g.c) {k j bs} {v : Val}
    (h : TypedPat n g (.con (some k) (List.replicate j .any)) t bs) (hv : Has n c m v t) :
    (pmatch e [] (.con (some k) (List.replicate (arity e k) .any)) v []).sane = true := by
  cases h with | con _ _ ps entry =>
  obtain ⟨⟨size,own⟩,found,sig,count⟩ := he.2.1 _ _ entry
  obtain ⟨tag,vs,ns,fs,rfl,sig',same,rel⟩ := conCanonical ok sig hv
  have width : arity e k = size := by simp [arity,resolveEq,found]
  rw [width,pmatch,resolveEq,found]
  simp only [same,List.length_replicate,and_self,ite_true]
  split
  · subst tag
    cases Option.some.inj (sig.symm.trans sig')
    have len : List.length (vs : List Val) = size := (relLength rel).trans (by simpa [specialize] using count)
    rw [ite_eq_left len,← len,wildcards]
    rfl
  · rfl

mutual
  theorem shapeSound (ok : ctOK c) (bools : hasBooleans c) (lists : hasLists c)
      (he : nsAll2 (typeCtor c) e g.c) : ∀ (s : Shape) (t : Ty) (v : Val),
      typeShape n g s t → Has n c m v t → shapeHolds e s v = true
    | .any, _, _, _, _ => by rw [shapeHolds]
    | .prim p, _, _, h, hv => by
      rw [typeShape] at h
      subst h
      rw [shapeHolds]
      exact decide_eq_true (primSound ok bools p hv)
    | .con _, _, _, h, hv => by
      rw [typeShape] at h
      obtain ⟨_,_,p⟩ := h
      rw [shapeHolds]
      exact conSound ok he p hv
    | .tuple ss, _, _, h, hv => by
      rw [typeShape] at h
      obtain ⟨ts,rfl,h⟩ := h
      obtain ⟨vs,rfl,rel⟩ := tupleCanonical ok hv
      rw [shapeHolds]
      exact shapesSound ok bools lists he ss ts vs h rel
    | .list s, _, _, h, hv => by
      rw [typeShape] at h
      obtain ⟨t,rfl,h⟩ := h
      obtain ⟨vs,eq,typed⟩ := listCanonical ok lists _ hv
      rw [shapeHolds,eq]
      exact List.all_eq_true.mpr fun w hw => shapeSound ok bools lists he s t w h (typed w hw)
  theorem shapesSound (ok : ctOK c) (bools : hasBooleans c) (lists : hasLists c)
      (he : nsAll2 (typeCtor c) e g.c) : ∀ (ss : List Shape) (ts : List Ty)
      (vs : List Val), typeShapes n g ss ts → listRel (Has n c m) vs ts → shapesHold e ss vs = true
    | [], [], [], _, _ => by rw [shapesHold]
    | s::ss, t::ts, v::vs, h, hv => by
      rw [typeShapes] at h
      rw [shapesHold,Bool.and_eq_true]
      exact ⟨shapeSound ok bools lists he s t v h.1 hv.1,shapesSound ok bools lists he ss ts vs h.2 hv.2⟩
    | _, [], _::_, _, hv | _, _::_, [], _, hv => hv.elim
    | [], _::_, _, h, _ | _::_, [], _, h, _ => by simp [typeShapes] at h
end

end Hol2Lean.CakeML.Ref
