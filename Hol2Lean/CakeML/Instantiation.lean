import Hol2Lean.CakeML.ReferenceEnv

namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store Classical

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

theorem subBool : sub args Tbool = Tbool := subClosed _ (by simp [Tbool,checkFree])

theorem subExn : sub args Texn = Texn := subClosed _ (by simp [Texn,checkFree])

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

private noncomputable def envOf (xs : List MLString) (ts : List Ty) :=
  fupdateList fempty (xs.zip ts).reverse

private theorem envMap (xs : List MLString) (ts : List Ty) (x : MLString) :
    flookup (envOf xs (ts.map (sub args))) x =
      (flookup (envOf xs ts) x).map (sub args) := by
  induction xs generalizing ts <;> cases ts <;>
    simp [envOf,fupdateList,flookup_empty,flookup_update]
  case cons.cons y ys ih a ts => split <;> first | rfl | simpa [envOf,fupdateList] using ih ts

private theorem subField (xs : List MLString) (ts : List Ty) :
    ∀ t, checkFree 0 xs t → sub args (substType (envOf xs ts) t) =
      substType (envOf xs (ts.map (sub args))) t :=
  tyInduct (P := fun t => checkFree 0 xs t → sub args (substType (envOf xs ts) t) =
      substType (envOf xs (ts.map (sub args))) t)
    (fun x _ => by
      rw [substType,substType,envMap]
      cases flookup (envOf xs ts) x <;> simp [optionCase,sub,instantiate])
    (fun _ => by simp [checkFree])
    (fun ts ih i h => by
      simp only [substType,subApp,List.map_map]
      rw [checkFree] at h
      exact congrArg (fun l => Ty.app l i) (List.map_congr_left (fun x hx => ih x hx (h x hx))))

theorem subSpecialize (xs : List MLString) (ts : List Ty) {fields : List Ty}
    (free : ∀ t ∈ fields, checkFree 0 xs t) :
    (specialize xs ts fields).map (sub args) = specialize xs (ts.map (sub args)) fields := by
  rw [specialize,specialize,List.map_map]
  exact List.map_congr_left (fun t ht => subField xs ts t (free t ht))

mutual
theorem Typed.closed {g d e t} (typed : Typed g d e t) (h : Base g d) : checkFree 0 [] t :=
  match typed with
  | .lit => freeLit _
  | .raise free _ => h.zero ▸ free
  | .con free _ _ _ => by simpa only [checkFree,h.zero] using free
  | .tuple es => by simpa only [Ttup,checkFree] using es.closed h
  | .log .. => by simp [Tbool,checkFree]
  | .ifE _ yes _ => yes.closed h
  | .mat _ ne rows => rows.closed h ne
  | .handle e _ _ => e.closed h
  | .typed free names _ => astClosed h.globalOK.2.2 _ free names
  | .located e => e.closed h
  | .openE entry e => e.closed (h.opened entry)
  | .assert e _ => e.closed h
  | .var (x := x) len free entry =>
    subFree (h.zero ▸ free) _ (len ▸ (h.lookup x).2 _ _ ((h.lookup x).1.symm.trans entry))
  | .app _ _ free => h.zero ▸ free
  | .letE bound body => body.closed (h.opt _ (bound.closed h))
  | .letrec fs body => body.closed (h.vars fs.functions (by simp [h.zero]))
  | .fn free body => by
    have fa : checkFree 0 [] _ := h.zero ▸ free
    simp [Tfn,checkFree,fa,body.closed (h.bind _ fa)]

theorem TypedRows.closed {g d rows a t} (typed : TypedRows g d rows a t) (h : Base g d)
    (ne : rows ≠ []) : checkFree 0 [] t :=
  match typed with
  | .nil => (ne rfl).elim
  | .cons _ p _ e _ => e.closed (h.binds (h.zero ▸ (p.free h.globalOK.2.2).2))

theorem TypedList.closed {g d es ts} (typed : TypedList g d es ts) (h : Base g d) :
    ∀ t ∈ ts, checkFree 0 [] t :=
  match typed with
  | .nil => by simp
  | .cons e es => List.forall_mem_cons.mpr ⟨e.closed h,es.closed h⟩
end

theorem subPrim (p : Prim) : sub args (primType p) = primType p := by
  cases p <;> (try cases ‹WordSize›) <;>
    simp [primType,Tint,Tbool,Tchar,Tstring,Tword8,Tword64,Tdouble,subApp]

theorem subOp {op ts} (ht : typeOp op ts t) :
    typeOp op (ts.map (sub args)) (sub args t) := by
  cases op <;> simp only [typeOp] at *
  case arith o p =>
    obtain ⟨same,rfl,count⟩ := ht
    refine ⟨fun u hu => ?_,subPrim p,by rwa [List.length_map]⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    rw [same w hw,subPrim]
  case convert p q =>
    obtain ⟨rfl,rfl,h⟩ := ht
    exact ⟨by simp [subPrim],subPrim q,h⟩
  case test o p =>
    obtain ⟨rfl,rfl,h⟩ := ht
    exact ⟨by simp [subPrim],subPrim .bool,h⟩
  all_goals first
    | obtain ⟨rfl,a,rfl⟩ := ht
    | obtain ⟨rfl,rfl⟩ := ht
    | obtain ⟨a,rfl,rfl⟩ := ht
    | obtain ⟨a,rfl⟩ := ht
    | subst ts
  all_goals simp [Tref,Ttup,Tbool,Tint,Tchar,Tstring,Tword8,Tword8array,Tlist,Tvector,Tarray,subApp,subFn]

noncomputable def subBindings (args : List Ty) (bs : Bindings) : Bindings :=
  bs.map (fun p => (p.1,sub args p.2))

theorem lookupBindings (args : List Ty) (bs : Bindings) (x : MLString) :
    Lib.lookup (subBindings args bs) x = (Lib.lookup bs x).map (sub args) := by
  induction bs <;> simp_all [subBindings,Lib.lookup]
  split <;> rfl

structure Subst (args : List Ty) (g : TypeEnv) (d d' : Context) : Prop where
  env : okEnv g
  len : numTvs d = args.length
  free : ∀ a ∈ args, checkFree (numTvs d') [] a
  lookup : ∀ x ys u, lookupVar x d g = some (List.length ys,u) →
    ∃ v, lookupVar x d' g = some (ys.length,v) ∧
      sub args (sub ys u) = sub (ys.map (sub args)) v

variable {d' : Context}

theorem substitution (h : Base g d) (free : ∀ a ∈ args, checkFree n [] a) :
    Subst args g (bindTvar args.length d) (bindTvar n d) := by
  refine ⟨h.globalOK,?_,?_,?_⟩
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
  refine ⟨w.env,w.len,w.free,?_⟩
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
  theorem TypedPat.substitute {p t bs} (h : TypedPat args.length g p t bs) (ok : okEnv g)
      (free : ∀ a ∈ args, checkFree n [] a) : TypedPat n g p (sub args t) (subBindings args bs) :=
    match h with
    | .any f => .any (subFree free _ f)
    | .var f => .var (subFree free _ f)
    | .lit l => (subClosed _ (freeLit _)).symm ▸ TypedPat.lit l
    | .con (names := names) (args := ys) f len ps entry => by
      rw [subApp]
      exact .con (List.forall_mem_map.mpr fun a ha => subFree free a (f a ha))
        ((List.length_map _).trans len)
        (subSpecialize names ys (ok.2.1 _ _ entry) ▸ ps.substitute ok free) entry
    | .tuple ps => by simpa only [Ttup,subApp] using TypedPat.tuple (ps.substitute ok free)
    | .ref p => by simpa [Tref,subApp] using TypedPat.ref (p.substitute ok free)
    | .as p => by simpa [subBindings] using TypedPat.as (p.substitute ok free)
    | .or p q nd same => .or (p.substitute ok free) (q.substitute ok free)
        (by simpa [subBindings,Function.comp_def] using nd) (same.map _)
    | .typed f names p => by
      have closed := subClosed (args := args) _ (astClosed ok.2.2 _ f names)
      rw [closed]
      exact .typed f names (closed ▸ p.substitute ok free)
  theorem TypedPats.substitute {ps ts bs} (h : TypedPats args.length g ps ts bs) (ok : okEnv g)
      (free : ∀ a ∈ args, checkFree n [] a) :
      TypedPats n g ps (ts.map (sub args)) (subBindings args bs) :=
    match h with
    | .nil => .nil
    | .cons p ps => by
      simpa [subBindings] using TypedPats.cons (p.substitute ok free) (ps.substitute ok free)
end

variable {o : TypeEnv} in
theorem lookupMask (x : Name) : lookupVar x (mask (hides o.v) d) (extendTypes o g) = match x with
    | .short _ => (nsLookup o.v x).or (lookupVar x d g)
    | .long .. => nsLookup (extendTypes o g).v x := by
  cases x with
  | long => rfl
  | short x =>
    simp only [lookupVar,lookupE,localMask,extendTypes,nsLookupAppend,Lib.cond,hides]
    obtain ⟨p,e⟩ : ∃ p, nsLookup o.v (.short x) = p := ⟨_,rfl⟩
    cases p <;> simp [e,Lib.optionCase]

/-- Types found in an opened module are closed, so substitution only affects
    the local names that stay visible. -/
theorem Subst.opened {path o} (w : Subst args g d d') (e : openTypes path g = some o) :
    Subst args (extendTypes o g) (mask (hides o.v) d) (mask (hides o.v) d') := by
  have inner := okOpen w.env e
  have ok := okExtend w.env inner
  refine ⟨ok,maskTvs.trans w.len,maskTvs.symm ▸ w.free,fun x ys u => ?_⟩
  rw [lookupMask,lookupMask]
  cases x with
  | long => exact fun entry => ⟨u,entry,subCompose ys u (ok.1 _ _ entry)⟩
  | short x =>
    dsimp only
    cases found : nsLookup o.v (.short x) with
    | none => simpa only [Option.none_or] using w.lookup (.short x) ys u
    | some p =>
      simp only [Option.some_or,Option.some.injEq]
      rintro rfl
      exact ⟨u,rfl,subCompose ys u (inner.1 _ _ found)⟩

theorem primFree (p : Prim) : checkFree 0 [] (primType p) := by
  cases p <;> try (rename_i n; cases n)
  all_goals simp [primType,checkFree,Tbool,Tint,Tchar,Tstring,Tword8,Tword64,Tdouble]

mutual
  theorem shapeSub (ok : okEnv g) (free : ∀ a ∈ args, checkFree n [] a) :
      ∀ s t, typeShape args.length g s t → typeShape n g s (sub args t)
    | .any, _, _ => by rw [typeShape]; trivial
    | .prim p, _, h => by
      rw [typeShape] at h ⊢
      subst h
      exact subClosed _ (primFree p)
    | .con _, _, h => by
      rw [typeShape] at h ⊢
      obtain ⟨k,bs,p⟩ := h
      exact ⟨k,_,p.substitute ok free⟩
    | .tuple ss, _, h => by
      rw [typeShape] at h ⊢
      obtain ⟨ts,rfl,h⟩ := h
      exact ⟨_,subApp _ _,shapesSub ok free ss ts h⟩
    | .list s, _, h => by
      rw [typeShape] at h ⊢
      obtain ⟨t,rfl,h⟩ := h
      exact ⟨_,subApp _ _,shapeSub ok free s t h⟩
  theorem shapesSub (ok : okEnv g) (free : ∀ a ∈ args, checkFree n [] a) :
      ∀ ss ts, typeShapes args.length g ss ts → typeShapes n g ss (ts.map (sub args))
    | [], [], _ => by rw [List.map_nil,typeShapes]; trivial
    | s::ss, t::ts, h => by
      rw [typeShapes] at h
      rw [List.map_cons,typeShapes]
      exact ⟨shapeSub ok free s t h.1,shapesSub ok free ss ts h.2⟩
    | [], _::_, h | _::_, [], h => by simp [typeShapes] at h
end

mutual
  theorem Typed.substitute {g d d' e t} (h : Typed g d e t) (w : Subst args g d d') :
      Typed g d' e (sub args t) :=
    match h with
    | .lit => (subClosed _ (freeLit _)).symm ▸ Typed.lit
    | .raise free e => .raise (w.check free) (subExn ▸ e.substitute w)
    | .con (names := names) (args := ys) free len es entry => by
      rw [subApp]
      exact .con (List.forall_mem_map.mpr fun a ha => w.check (free a ha))
        (len.trans (List.length_map _).symm)
        (subSpecialize names ys (w.env.2.1 _ _ entry) ▸ es.substitute w) entry
    | .tuple es => by simpa only [Ttup,subApp] using Typed.tuple (es.substitute w)
    | .log a b => subBool.symm ▸ .log (subBool ▸ a.substitute w) (subBool ▸ b.substitute w)
    | .ifE a b e => .ifE (subBool ▸ a.substitute w) (b.substitute w) (e.substitute w)
    | .mat e ne rows => .mat (e.substitute w) ne (rows.substitute w)
    | .handle e ne rows => .handle (e.substitute w) ne (subExn ▸ rows.substitute w)
    | .typed f names e => by
      have closed := subClosed (args := args) _ (astClosed w.env.2.2 _ f names)
      rw [closed]
      exact .typed f names (closed ▸ e.substitute w)
    | .located e => .located (e.substitute w)
    | .openE entry e => .openE entry (e.substitute (w.opened entry))
    | .assert e s => .assert (e.substitute w) (shapeSub w.env w.free _ _ (w.len ▸ s))
    | .var len free entry => w.var len free entry
    | .app es op free => .app (es.substitute w) (subOp op) (w.check free)
    | .fn free body => by simpa only [subFn] using Typed.fn (w.check free) (body.substitute (w.name _ _))
    | .letE bound body => .letE (bound.substitute w) (body.substitute (w.opt _ _))
    | .letrec fs body => .letrec (fs.substitute (w.vars _)) (body.substitute (w.vars _))

  theorem TypedList.substitute {g d d' es ts} (h : TypedList g d es ts) (w : Subst args g d d') :
      TypedList g d' es (ts.map (sub args)) :=
    match h with
    | .nil => .nil
    | .cons e es => .cons (e.substitute w) (es.substitute w)

  theorem TypedRows.substitute {g d d' rows a t} (h : TypedRows g d rows a t) (w : Subst args g d d') :
      TypedRows g d' rows (sub args a) (sub args t) :=
    match h with
    | .nil => .nil
    | .cons nd p guard e rows =>
      .cons nd ((w.len ▸ p).substitute w.env w.free) (fun x hx => subBool ▸ (guard x hx).substitute (w.vars _))
        (e.substitute (w.vars _)) (rows.substitute w)

  theorem TypedFuns.substitute {g d d' fs bs} (h : TypedFuns g d fs bs) (w : Subst args g d d') :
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
