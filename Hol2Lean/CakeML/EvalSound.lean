import Hol2Lean.CakeML.ReferenceEnv

namespace Hol2Lean.CakeML.Ref
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env} {s : State α}

def Safe.{u} (c : Ctors) (g : TypeEnv) (d : Context) (e : Expr) (t : Ty) : Prop :=
  ∀ {α : Type u} (s : State α) (m : StoreTypes) (env : Env),
    StoreOK c s.refs m → Matches c m env g d →
    ∃ f store v, storeTypeExtension m f ∧ StoreOK c store f ∧
      evalOne e s env = ({s with refs := store}, .val v) ∧ Has 0 c f v t

theorem trans {m f j : StoreTypes} (a : storeTypeExtension m f) (b : storeTypeExtension f j) :
    storeTypeExtension m j := store_type_extension_trans Nat CellType _ _ _ ⟨a,b⟩

theorem refl (m : StoreTypes) : storeTypeExtension m m := store_type_extension_refl Nat CellType m

theorem consEval (e : Expr) (es : List Expr) (s : State α) (env : Env) :
    evaluate s env (e::es) =
    match evalOne e s env with
    | (s',.err err) => (s',.err err)
    | (s',.val v) =>
      match evaluate s' env es with
      | (s'',.err err) => (s'',.err err)
      | (s'',.val vs) => (s'',.val (v::vs)) := by
  simp only [evaluate,List.map_cons,sequence]
  rcases h : evalOne e s env with ⟨_,_ | _⟩ <;> rfl

theorem sequenceSound {α : Type u} {s : State α} {es ts} (args : listRel (Safe.{u} c g d) es ts)
    (hs : StoreOK c s.refs m) (he : Matches c m env g d) :
    ∃ f store vs, storeTypeExtension m f ∧ StoreOK c store f ∧
      evaluate s env es = ({s with refs := store}, .val vs) ∧ listRel (Has 0 c f) vs ts := by
  induction es generalizing ts s m <;> cases ts <;> simp only [listRel] at args
  case cons.cons e es ih t ts =>
    obtain ⟨f,store,v,ext,typed,run,hv⟩ := args.1 s m env hs he
    obtain ⟨j,final,vs,later,out,rest,hvs⟩ := ih (s := {s with refs := store}) args.2 typed (he.weaken ext)
    exact ⟨j,final,v::vs,trans ext later,out,by rw [consEval,run]; simp only [rest],keep later hv,hvs⟩
  exact ⟨m,s.refs,[],refl m,hs,rfl,True.intro⟩

theorem safeApp {es ts op t} (ok : ctOK c) (h : Ground g d)
    (args : listRel (Safe.{u} c g d) es ts) (hop : typeOp op ts t) (free : checkFree (numTvs d) [] t) :
    Safe.{u} c g d (.app op es) t := by
  intro α s m env hs he
  obtain ⟨f,store,vs,ext,hf,run,values⟩ := sequenceSound (revRel args) hs he
  have ordered := revRel values
  rw [List.reverse_reverse] at ordered
  obtain ⟨j,final,v,later,out,step,hv⟩ := primitive s.ffi ok hf hop (h.zero ▸ free) ordered
  refine ⟨j,final,v,trans ext later,out,?_,hv⟩
  simp only [evaluate,List.map_reverse] at run
  simp only [evalOne,run,applyOp]
  erw [step]

theorem safeLet {x a b e body} (bound : Safe.{u} c g d e a)
    (tail : Safe.{u} c g (optBind x 0 a d) body b) :
    Safe.{u} c g d (.letE x e body) b := by
  intro α s m env hs he
  obtain ⟨f,store,v,ext,hf,run,hv⟩ := bound s m env hs he
  obtain ⟨j,last,w,later,out,rest,hw⟩ :=
    tail {s with refs := store} f _ hf ((he.weaken ext).opt x hv)
  exact ⟨j,last,w,trans ext later,out,by simpa only [evalOne,run] using rest,hw⟩

theorem literal (l : Literal) : Has 0 c m (.lit l) (literalType l) :=
  match l with
  | .int _ => roll .int
  | .char _ => roll .char
  | .str _ => roll .str
  | .word8 _ => roll .word8
  | .word64 _ => roll .word64
  | .float64 _ => roll .float64

theorem safeVar {i k u args} (h : Ground g d) (len : k = List.length args)
    (entry : lookupVar i d g = some (k,u)) :
    Safe c g d (.var i) (instantiate 0 args u) := by
  intro α s m env hs he
  obtain ⟨v,hv,typed⟩ := he.lookup (h.variableType len entry)
  exact ⟨m,_,v,refl m,hs,by simp [evalOne,resolveEq,hv],typed⟩

mutual
  theorem Typed.safe {e t d} (ok : ctOK c) (h : Ground g d) (typed : Typed g d e t) :
      Safe.{u} c g d e t :=
    match typed with
    | .lit => fun s m _ hs _ => ⟨m,s.refs,_,refl m,hs,by rw [evalOne]; rfl,literal _⟩
    | .var len _ entry => safeVar h len entry
    | .app args op free => safeApp ok h (args.safe ok h) op free
    | .letE bound body => safeLet (bound.safe ok h) (body.safe ok (h.opt _ (bound.closed h)))
    | .fn free body => fun s m env hs he =>
      ⟨m,s.refs,_,refl m,hs,by rw [evalOne]; rfl,
        roll (.closure (Γ := g) (Δ := d)
          ⟨h.globalOK,h.localOK,h.zero,he.1,he.2,h.zero ▸ free,body⟩)⟩

  theorem TypedList.safe {es ts d} (ok : ctOK c) (h : Ground g d) (typed : TypedList g d es ts) :
      listRel (Safe.{u} c g d) es ts :=
    match typed with
    | .nil => True.intro
    | .cons e es => ⟨e.safe ok h,es.safe ok h⟩
end

/-- Progress and preservation for expression lists. In this fragment
    evaluation neither calls the FFI nor consumes clock ticks. -/
theorem evaluateSound {es ts} (ok : ctOK c) (hg : okEnv g) (mono : Mono g.v)
    (hs : StoreOK c s.refs m) (he : typeEnv Has c m env g)
    (typed : TypedList g .empty es ts) :
    ∃ f store vs, storeTypeExtension m f ∧ StoreOK c store f ∧
      evaluate s env es = ({s with refs := store}, .val vs) ∧ listRel (Has 0 c f) vs ts :=
  sequenceSound (typed.safe ok (initial hg mono)) hs he

end Hol2Lean.CakeML.Ref
