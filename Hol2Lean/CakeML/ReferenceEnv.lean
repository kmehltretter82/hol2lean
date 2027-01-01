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

/-- All names visible to a ground expression have closed types.
    Local lookup agrees with the namespace the runtime must implement. -/
structure Ground (g : TypeEnv) (d : Context) : Prop where
  globalOK : okEnv g
  localOK : okContext d
  zero : numTvs d = 0
  mono : Mono (addContext d g.v)
  valid : okVals (addContext d g.v)
  same : ∀ i, lookupVar i d g = nsLookup (addContext d g.v) i

theorem initial (ok : okEnv g) (mono : Mono g.v) : Ground g .empty :=
  ⟨ok,True.intro,rfl,mono,ok.1,fun i => by
    cases i <;> simp [lookupVar,lookupE,localLookup,Lib.optionCase,addContext]⟩

theorem Ground.bind (h : Ground g d) (x : MLString) (free : checkFree 0 [] t) :
    Ground g (.name x 0 t d) := by
  refine ⟨h.globalOK,⟨by simpa [h.zero] using free,h.localOK⟩,h.zero,?_,?_,?_⟩
  case refine_3 =>
    intro i
    rw [addContext,lookupBind,← h.same]
    cases i <;> simp [lookupVar,lookupE,localLookup,shiftClosed 0 0 t free,Lib.optionCase]
    case short y => by_cases e : x = y <;> simp [e,Ne.symm]
  · intro i k a
    rw [addContext,lookupBind]
    split
    · exact fun e => (congrArg Prod.fst (Option.some.inj e)).symm
    · exact h.mono _ _ _
  · intro i p
    rw [addContext,lookupBind]
    split
    · exact fun e => (Option.some.inj e) ▸ free
    · exact h.valid _ _

theorem Ground.opt (h : Ground g d) (x) (free : checkFree 0 [] t) :
    Ground g (optBind x 0 t d) :=
  match x with | none => h | some y => h.bind y free

theorem Ground.variableType (h : Ground g d) {x k args u}
    (len : k = List.length args) (entry : lookupVar x d g = some (k,u)) :
    nsLookup (addContext d g.v) x = some (0,instantiate 0 args u) := by
  rw [h.same] at entry
  have z := h.mono _ _ _ entry
  rw [entry, List.length_eq_zero_iff.mp (len.symm.trans z), subEmpty, z]

theorem freeLit (l : Literal) : checkFree 0 [] (literalType l) := by
  cases l <;> simp [literalType,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,checkFree]

theorem Typed.closed {d e t} (typed : Typed g d e t) (h : Ground g d) : checkFree 0 [] t :=
  match typed with
  | .lit => freeLit _
  | .var len _ entry => h.valid _ _ (h.variableType len entry)
  | .app _ _ free => h.zero ▸ free
  | .letE bound body => body.closed (h.opt _ (bound.closed h))
  | .fn free body => by
    have fa : checkFree 0 [] _ := h.zero ▸ free
    simp [Tfn,checkFree,fa,body.closed (h.bind _ fa)]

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

theorem Matches.lookup (h : Matches c m env g d) {i}
    (entry : nsLookup (addContext d g.v) i = some (0,t)) :
    ∃ v, nsLookup env.v i = some v ∧ Has 0 c m v t :=
  h.2.2.1 _ _ entry

end Hol2Lean.CakeML.Ref
