import Hol2Lean.CakeML.ReferenceOps

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Store Classical

variable {g : TypeEnv} {d : Context} {c : Ctors} {m f : StoreTypes} {env : Env}
  {t : Ty} {x : MLString}

theorem subEmpty : ∀ t, instantiate 0 [] t = t :=
  tyInduct (P := fun t => instantiate 0 [] t = t)
    (fun _ => by rw [instantiate])
    (fun _ => by simp [instantiate])
    (fun ts ih i => by
      rw [instantiate]
      exact congrArg (fun l => Ty.app l i)
        ((List.map_congr_left (g := id) ih).trans (List.map_id _)))

theorem lookupBind {a : A} {e : Names A} (i : Name) :
    nsLookup (nsBind x a e) i = if i = .short x then some a else nsLookup e i := by
  cases e <;> cases i <;> simp [nsBind,nsLookup,Lib.lookup,eq_comm]

theorem bindSub {r : Name → A → B → Prop} {a b} {e : Names A} {e' : Names B}
    (h : nsSub r e e') (ab : r (.short x) a b) :
    nsSub r (nsBind x a e) (nsBind x b e') := by
  constructor
  · intro i v
    by_cases same : i = .short x <;> simp only [lookupBind,same,ite_true,ite_false,Option.some.injEq]
    · rintro rfl
      exact ⟨b,rfl,ab⟩
    · exact h.1 i v
  · intro p
    cases p <;> cases e <;> cases e' <;> simp [nsLookupMod,nsBind]
    case cons.bind.bind hd tl _ _ _ _ => exact h.2 (hd :: tl)

def Mono (e : ValEnv) := ∀ i k t, nsLookup e i = some (k,t) → k = 0

/-- No open type variables. Individual entries may still be type schemes. -/
structure Base (g : TypeEnv) (d : Context) : Prop where
  globalOK : okEnv g
  localOK : okContext d
  zero : numTvs d = 0

theorem Base.lookup (h : Base g d) (i : Name) :
    lookupVar i d g = nsLookup (addContext d g.v) i ∧ okVals (addContext d g.v) := by
  induction d
  case name y k u l ih =>
    obtain ⟨eq,ok⟩ := ih ⟨h.globalOK,h.localOK.2,h.zero⟩
    have z : numTvs l = 0 := h.zero
    have free : checkFree k [] u := by simpa [z] using h.localOK.1
    constructor
    · rw [addContext,lookupBind,← eq]
      cases i <;> simp [lookupVar,lookupE,localLookup,shiftClosed k 0 u free,Lib.optionCase]
      case short n => by_cases e : y = n <;> simp [e,Ne.symm]
    · intro j p
      rw [addContext,lookupBind]
      split
      · exact fun e => (Option.some.inj e) ▸ free
      · exact ok _ _
  case tvar n l ih =>
    have z := Nat.add_eq_zero_iff.mp h.zero
    cases i <;> simpa [lookupVar,lookupE,localLookup,z.1,addContext] using ih ⟨h.globalOK,h.localOK,z.2⟩
  exact ⟨by cases i <;> rfl,h.globalOK.1⟩

def Matches (c : Ctors) (m : StoreTypes) (env : Env) (g : TypeEnv) (d : Context) :=
  nsAll2 (typeCtor c) env.c g.c ∧
  nsAll2 (fun _ v p => Has p.1 c m v p.2) env.v (addContext d g.v)

theorem Matches.weaken (h : Matches c m env g d) (ext : storeTypeExtension m f) :
    Matches c f env g d :=
  ⟨h.1,nsAll2Mono h.2 fun _ _ _ => keep ext⟩

theorem Matches.opt (h : Matches c m env g d) {v} (x) (hv : Has 0 c m v t) :
    Matches c m {env with v := nsOptBind x v env.v} g (optBind x 0 t d) :=
  match x with
  | none => h
  | some _ => ⟨h.1,bindSub h.2.1 hv,bindSub h.2.2 hv⟩

theorem Base.opened {path o} (h : Base g d) (e : openTypes path g = some o) :
    Base (extendTypes o g) (mask (hides o.v) d) :=
  ⟨okExtend h.globalOK (okOpen h.globalOK e),maskOK h.localOK,maskTvs.trans h.zero⟩

/-- Opening succeeds at run time whenever it succeeds for the types, and the
    extended environments agree again. -/
theorem Matches.opened {path o} (h : Matches c m env g d) (e : openTypes path g = some o) :
    ∃ inner, openEnv path env = some inner ∧
      Matches c m (extendEnv inner env) (extendTypes o g) (mask (hides o.v) d) := by
  obtain ⟨ev,ec,_⟩ := openParts e
  obtain ⟨cs,hc,cc⟩ := nsAll2.opened (q := typeCtor c ()) h.1 ec
  obtain ⟨vs,hv,vv⟩ := nsAll2.opened (q := fun v (p : Nat × Ty) => Has p.1 c m v p.2) h.2 ((contextOpen path).trans ev)
  refine ⟨⟨vs,cs⟩,?_,cc.append h.1,?_⟩
  · simp only [openEnv,openModuleEq,hc,Option.map_some]
    erw [hv]; rfl
  · exact (vv.append h.2).congr (maskLookup o.v g.v) (maskMod o.v g.v)

theorem Matches.lookup (h : Matches c m env g d) {i}
    (entry : nsLookup (addContext d g.v) i = some (0,t)) :
    ∃ v, nsLookup env.v i = some v ∧ Has 0 c m v t :=
  h.2.2.1 _ _ entry

theorem Base.bind (h : Base g d) (x) (free : checkFree 0 [] t) : Base g (.name x 0 t d) :=
  ⟨h.globalOK,⟨by simpa [h.zero] using free,h.localOK⟩,h.zero⟩

theorem Base.opt (h : Base g d) (x) (free : checkFree 0 [] t) : Base g (optBind x 0 t d) :=
  match x with | none => h | some y => h.bind y free

@[simp] theorem numVars (bs : Bindings) (d : Context) :
    numTvs (bindVars 0 bs d) = numTvs d := by
  induction bs <;> simp_all [bindVars,numTvs]

theorem Base.binds (h : Base g d) {k} {bs : Bindings} (free : ∀ b ∈ bs, checkFree k [] b.2) :
    Base g (bindVars k bs d) := by
  induction bs
  case nil => exact h
  case cons b bs ih =>
    have rest := ih (fun b hb => free b (.tail _ hb))
    exact ⟨rest.globalOK,⟨freeMono (Nat.le_add_right _ _) _ (free b (.head _)),rest.localOK⟩,rest.zero⟩

theorem Base.vars (h : Base g d) {fs : Funs expressions.Expr} {bs Δ}
    (funcs : Functions expressions g Δ fs bs) (z : numTvs Δ = 0) : Base g (bindVars 0 bs d) := by
  induction funcs
  case cons free _ _ _ ih => exact ih.bind _ (z ▸ free)
  case nil => exact h

end Hol2Lean.CakeML.Ref
