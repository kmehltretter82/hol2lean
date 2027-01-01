import Hol2Lean.CakeML.Progress

namespace Hol2Lean.CakeML.Ref
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env} {s : State α}

variable {k n : Nat}

theorem safeApp {es ts op t} (ok : ctOK c) (ih : ∀ l < k, SoundAt.{u} c l)
    (args : listRel (Safe.{u} k 0 c g d) es ts) (hop : typeOp op ts t) (free : checkFree 0 [] t) :
    Safe.{u} k 0 c g d (.app op es) t := by
  intro α s m env le hs he
  rw [evalApp,quiet]
  cases sequenceSound (revRel args) le hs he
  case success f refs ticks vs ext typed run values time =>
    have lt := listClock s env es.reverse
    rw [run] at lt ⊢
    have ordered := revRel values
    rw [List.reverse_reverse] at ordered
    have call := dispatchSound (s := {s with refs,clock := ticks}) ok ih (Nat.le_trans lt le) typed hop free ordered
    exact Checked.chain call ext (fun h => time (fun e he => h.2 _ (List.mem_reverse.mp he))) And.left
  case timeout f refs ext typed run no =>
    exact .timeout f refs ext typed (by rw [run]; rfl)
      (fun h => no (fun e he => h.2 _ (List.mem_reverse.mp he)))

theorem safeLet {x a b e body} (bound : Safe.{u} k 0 c g d e a)
    (tail : Safe.{u} k 0 c g (optBind x 0 a d) body b) :
    Safe.{u} k 0 c g d (.letE x e body) b := by
  intro α s m env le hs he
  rw [(unfoldClock s _ _).1,layer,quiet]
  simp only [← evalFixed]
  cases bound s m env le hs he
  case success f refs ticks v ext typed run hv time =>
    have lt := (unfoldClock s e env).2
    rw [run] at lt ⊢
    exact Checked.chain (tail {s with refs,clock := ticks} f _
      (Nat.le_trans lt le) typed ((he.weaken ext).opt x hv)) ext (fun h => time h.1) And.right
  case timeout f refs ext typed run no =>
    exact .timeout f refs ext typed (by rw [run]; rfl) (fun h => no h.1)

theorem safeRec {fs bs body t} (h : Base g d) (funcs : TypedFuns g (bindVars 0 bs d) fs bs)
    (tail : Safe.{u} k 0 c g (bindVars 0 bs d) body t) : Safe.{u} k 0 c g d (.letrec fs body) t := by
  intro α s m env le hs he
  have nd := (functionNames funcs.functions).1
  rw [(unfoldClock s _ _).1,layer,quiet]
  simp only [← evalFixed]
  erw [ite_eq_left nd]
  exact tail s m _ le hs (recursiveMatch h he funcs.functions nd)

theorem literal (l : Literal) : Has n c m (.lit l) (literalType l) :=
  match l with
  | .int _ => roll .int
  | .char _ => roll .char
  | .str _ => roll .str
  | .word8 _ => roll .word8
  | .word64 _ => roll .word64
  | .float64 _ => roll .float64

theorem binderCount (h : Base g d) (n) : numTvs (bindTvar n d) = n := by
  unfold bindTvar
  split <;> simp_all [numTvs,h.zero]

theorem safeValue {e t} (ok : ctOK c) (h : Base g d)
    (typed : Typed g (bindTvar n d) e t) (value : isValue e) :
    Safe.{u} k n c g d e t := by
  intro α s m env _ hs he
  cases typed <;> simp only [isValue] at value
  case var j args i ty len free entry =>
    rw [(bindMore h.localOK h.zero n).lookup,(h.lookup i).1] at entry
    obtain ⟨v,hv,ht⟩ := he.2.2.1 _ _ entry
    rw [binderCount h] at free
    refine .success m s.refs s.clock v (refl m) hs ?_ (valueSubst ht len ok free) (fun _ => rfl)
    rw [(unfoldClock s _ _).1,layer]
    simp only [resolveEq]
    erw [hv]
    rfl
  case fn a x body b fa typed =>
    rw [binderCount h] at fa
    exact .success m s.refs s.clock (.closure env x body) (refl m) hs (by rw [(unfoldClock s _ _).1,layer]; rfl)
      (roll (.closure (Γ := g) (Δ := d) ⟨h.globalOK,h.localOK,h.zero,he.1,he.2,fa,typed⟩)) (fun _ => rfl)
  case lit l =>
    exact .success m s.refs s.clock (.lit l) (refl m) hs (by rw [(unfoldClock s _ _).1,layer]; rfl)
      (literal l) (fun _ => rfl)

mutual
  theorem Typed.safe {e t d} (ok : ctOK c) (ih : ∀ l < k, SoundAt.{u} c l)
      (h : Base g d) (typed : Typed g d e t) : Safe.{u} k 0 c g d e t :=
    match typed with
    | .lit => safeValue ok h .lit trivial
    | .var len free entry => safeValue (n := 0) ok h (.var len free entry) trivial
    | .fn free body => safeValue (n := 0) ok h (.fn free body) trivial
    | .app args op free => safeApp ok ih (args.safe ok ih h) op (h.zero ▸ free)
    | .letE bound body =>
      safeLet (bound.safe ok ih h) (body.safe ok ih (h.opt _ (bound.closed h)))
    | .letrec fs body =>
      safeRec h fs (body.safe ok ih (h.vars fs.functions (by simp [h.zero])))

  theorem TypedList.safe {es ts d} (ok : ctOK c) (ih : ∀ l < k, SoundAt.{u} c l)
      (h : Base g d) (typed : TypedList g d es ts) : listRel (Safe.{u} k 0 c g d) es ts :=
    match typed with
    | .nil => True.intro
    | .cons e es => ⟨e.safe ok ih h,es.safe ok ih h⟩
end

theorem soundAt (ok : ctOK c) (k) : SoundAt.{u} c k :=
  Nat.strongRecOn (motive := SoundAt.{u} c) k
    fun _ ih _ _ _ _ h typed => Typed.safe ok ih h typed

theorem TypedList.polymorphic {es ts} (ok : ctOK c) (h : Base g d)
    (typed : TypedList g (bindTvar n d) es ts) (values : n ≠ 0 → ∀ e ∈ es, isValue e) :
    listRel (Safe.{u} k n c g d) es ts :=
  match typed with
  | .nil => True.intro
  | .cons e es =>
    ⟨if z : n = 0 then by subst n; exact soundAt ok k h e
     else safeValue ok h e (values z _ (.head _)),
     es.polymorphic ok h (fun nz _ mem => values nz _ (.tail _ mem))⟩

/-- Expression-list soundness at any clock and binder count.
    The value restriction is required only when generalizing. -/
theorem evaluateSound {es ts} (ok : ctOK c) (h : Base g d) (hs : StoreOK c s.refs m)
    (he : Matches c m env g d) (values : n ≠ 0 → ∀ e ∈ es, isValue e)
    (typed : TypedList g (bindTvar n d) es ts) :
    Checked c m s (∀ e ∈ es, quiet e) (fun f vs => listRel (Has n c f) vs ts) (evaluate s env es) :=
  sequenceSound (typed.polymorphic ok h values) (Nat.le_refl _) hs he

theorem callFreeSound {es ts} (ok : ctOK c) (hg : okEnv g)
    (hs : StoreOK c s.refs m) (he : typeEnv Has c m env g)
    (typed : TypedList g .empty es ts) (q : ∀ e ∈ es, quiet e) :
    ∃ f store vs, storeTypeExtension m f ∧ StoreOK c store f ∧
      evaluate s env es = ({s with refs := store}, .val vs) ∧ listRel (Has 0 c f) vs ts := by
  cases evaluateSound (n := 0) ok (d := .empty) ⟨hg,trivial,rfl⟩ hs he (fun ne => (ne rfl).elim) typed
  case success f refs k vs ext out run hv time =>
    exact ⟨f,refs,vs,ext,out,time q ▸ run,hv⟩
  case timeout no => exact (no q).elim

end Hol2Lean.CakeML.Ref
