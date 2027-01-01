import Hol2Lean.CakeML.ReferenceEnv

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Store Classical

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env}

variable {args : List Ty} {n k : Nat} {t : Ty}

noncomputable abbrev sub (args : List Ty) := instantiate 0 args

theorem subIndex (i : Nat) (lt : i < args.length) : sub args (.db i) = args[i] := by
  simp [sub,instantiate,lt,elValid i args lt]

theorem subFree (free : ∀ a ∈ args, checkFree n [] a) :
    ∀ t, checkFree args.length [] t → checkFree n [] (sub args t) :=
  tyInduct (P := fun t => checkFree args.length [] t → checkFree n [] (sub args t))
    (fun _ => by simp [checkFree])
    (fun i h => by simp only [checkFree] at h; exact (subIndex i h).symm ▸ free _ (List.getElem_mem h))
    (fun ts ih i => by
      simp only [sub,instantiate,checkFree,List.forall_mem_map]
      exact fun h a ha => ih a ha (h a ha))

theorem subApp (ts : List Ty) (i : Nat) :
    sub args (.app ts i) = .app (ts.map (sub args)) i := by rw [sub,instantiate]

@[simp] theorem subFn (a b : Ty) : sub args (Tfn a b) = Tfn (sub args a) (sub args b) :=
  subApp _ _

theorem subClosed : ∀ t, checkFree 0 [] t → sub args t = t :=
  tyInduct (P := fun t => checkFree 0 [] t → sub args t = t)
    (fun _ => by simp [checkFree]) (fun _ => by simp [checkFree])
    (fun ts ih i h => by
      rw [checkFree] at h
      exact (subApp ts i).trans (congrArg (fun l => Ty.app l i)
        ((List.map_congr_left (g := id) (fun a ha => ih a ha (h a ha))).trans (List.map_id _))))

theorem subCompose (ys : List Ty) :
    ∀ t, checkFree ys.length [] t → sub args (sub ys t) = sub (ys.map (sub args)) t :=
  tyInduct (P := fun t => checkFree ys.length [] t → sub args (sub ys t) = sub (ys.map (sub args)) t)
    (fun _ => by simp [checkFree])
    (fun i h => by
      simp only [checkFree] at h
      rw [subIndex i h,subIndex (args := ys.map (sub args)) i (by simpa),List.getElem_map])
    (fun ts ih i h => by
      simp only [subApp,List.map_map]
      rw [checkFree] at h
      exact congrArg (fun l => Ty.app l i) (List.map_congr_left (fun x hx => ih x hx (h x hx))))

theorem Typed.closed {d e t} (typed : Typed g d e t) (h : Base g d) : checkFree 0 [] t :=
  match typed with
  | .lit => freeLit _
  | .var (x := x) len free entry =>
    subFree (h.zero ▸ free) _ (len ▸ (h.lookup x).2 _ _ ((h.lookup x).1.symm.trans entry))
  | .app _ _ free => h.zero ▸ free
  | .letE bound body => body.closed (h.opt _ (bound.closed h))
  | .letrec fs body => body.closed (h.vars fs.functions (by simp [h.zero]))
  | .fn free body => by
    have fa : checkFree 0 [] _ := h.zero ▸ free
    simp [Tfn,checkFree,fa,body.closed (h.bind _ fa)]

theorem subOp {op ts} (ht : typeOp op ts t) :
    typeOp op (ts.map (sub args)) (sub args t) := by
  cases op <;> simp only [typeOp] at *
  all_goals first | obtain ⟨a,rfl,rfl⟩ := ht | obtain ⟨a,rfl⟩ := ht | subst ts
  all_goals simp [Tref,Ttup,subApp,subFn]

noncomputable def subBindings (args : List Ty) (bs : Bindings) : Bindings :=
  bs.map (fun p => (p.1,sub args p.2))

theorem lookupBindings (args : List Ty) (bs : Bindings) (x : MLString) :
    Lib.lookup (subBindings args bs) x = (Lib.lookup bs x).map (sub args) := by
  induction bs <;> simp_all [subBindings,Lib.lookup]
  split <;> rfl

structure Subst (args : List Ty) (g : TypeEnv) (d d' : Context) : Prop where
  len : numTvs d = args.length
  free : ∀ a ∈ args, checkFree (numTvs d') [] a
  lookup : ∀ x ys u, lookupVar x d g = some (List.length ys,u) →
    ∃ v, lookupVar x d' g = some (ys.length,v) ∧
      sub args (sub ys u) = sub (ys.map (sub args)) v

variable {d' : Context}

theorem substitution (h : Base g d) (free : ∀ a ∈ args, checkFree n [] a) :
    Subst args g (bindTvar args.length d) (bindTvar n d) := by
  refine ⟨?_,?_,?_⟩
  case refine_3 =>
    intro x ys u entry
    rw [(bindMore h.localOK h.zero _).lookup,(h.lookup x).1] at entry
    exact ⟨u,((bindMore h.localOK h.zero n).lookup x).trans ((h.lookup x).1.trans entry),
      subCompose ys u ((h.lookup x).2 _ _ entry)⟩
  all_goals unfold bindTvar; split <;> simp_all [numTvs,h.zero]

theorem shiftZero : ∀ t, shift 0 0 t = t :=
  tyInduct (P := fun t => shift 0 0 t = t)
    (fun _ => by rw [shift]) (fun _ => by simp [shift])
    (fun ts ih i => by
      rw [shift]
      exact congrArg (fun l => Ty.app l i)
        ((List.map_congr_left (g := id) ih).trans (List.map_id _)))

theorem lookupLocal (x : MLString) (i : Name) :
    lookupVar i (.name x 0 t d) g = if i = .short x then some (0,t) else lookupVar i d g := by
  cases i <;> simp [lookupVar,lookupE,localLookup,shiftZero,Lib.optionCase]
  case short y => by_cases e : x = y <;> simp [e,Ne.symm]

theorem Subst.name (w : Subst args g d d') (x t) :
    Subst args g (.name x 0 t d) (.name x 0 (sub args t) d') := by
  refine ⟨w.len,w.free,?_⟩
  intro i ys u
  simp only [lookupLocal]
  split
  · simp [eq_comm (a := 0)]
    rintro rfl rfl
    exact ⟨_,⟨rfl,rfl⟩,by simp [sub,subEmpty]⟩
  · exact w.lookup _ _ _

theorem Subst.vars (w : Subst args g d d') :
    ∀ bs, Subst args g (bindVars 0 bs d) (bindVars 0 (subBindings args bs) d')
  | [] => w
  | (x,t)::bs => (w.vars bs).name x t

theorem Subst.opt (w : Subst args g d d') (x t) :
    Subst args g (optBind x 0 t d) (optBind x 0 (sub args t) d') :=
  match x with | none => w | some y => w.name y t

theorem Subst.check (w : Subst args g d d') (h : checkFree (numTvs d) [] t) :
    checkFree (numTvs d') [] (sub args t) := subFree w.free _ (w.len ▸ h)

theorem Subst.var (w : Subst args g d d') {x ys u} (len : k = List.length ys)
    (free : ∀ a ∈ ys, checkFree (numTvs d) [] a) (entry : lookupVar x d g = some (k,u)) :
    Typed g d' (.var x) (sub args (sub ys u)) := by
  obtain ⟨v,hv,eq⟩ := w.lookup x ys u (len ▸ entry)
  rw [eq]
  exact .var (List.length_map _).symm (List.forall_mem_map.mpr fun a ha => w.check (free a ha)) hv

mutual
  theorem Typed.substitute {d d' e t} (h : Typed g d e t) (w : Subst args g d d') :
      Typed g d' e (sub args t) :=
    match h with
    | .lit => (subClosed _ (freeLit _)).symm ▸ Typed.lit
    | .var len free entry => w.var len free entry
    | .app es op free => .app (es.substitute w) (subOp op) (w.check free)
    | .fn free body => by simpa only [subFn] using Typed.fn (w.check free) (body.substitute (w.name _ _))
    | .letE bound body => .letE (bound.substitute w) (body.substitute (w.opt _ _))
    | .letrec fs body => .letrec (fs.substitute (w.vars _)) (body.substitute (w.vars _))

  theorem TypedList.substitute {d d' es ts} (h : TypedList g d es ts) (w : Subst args g d d') :
      TypedList g d' es (ts.map (sub args)) :=
    match h with
    | .nil => .nil
    | .cons e es => .cons (e.substitute w) (es.substitute w)

  theorem TypedFuns.substitute {d d' fs bs} (h : TypedFuns g d fs bs) (w : Subst args g d d') :
      TypedFuns g d' fs (subBindings args bs) :=
    match h with
    | .nil => .nil
    | .cons (f := f) free body rest fresh => by
      have valid := w.check free
      rw [subFn] at valid
      simpa only [subBindings,List.map_cons,subFn] using
        TypedFuns.cons (f := f) valid (body.substitute (w.name _ _)) (rest.substitute w)
          (by simp [lookupBindings,fresh])
end

end Hol2Lean.CakeML.Ref
