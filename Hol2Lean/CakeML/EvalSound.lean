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
  case raised f refs ticks x ext typed run hx no =>
    exact .raised f refs ticks x ext typed (by rw [run]; rfl) hx
      (fun h => no (fun e he => h.2 _ (List.mem_reverse.mp he)))
  case timeout f refs ext typed run no =>
    exact .timeout f refs ext typed (by rw [run]; rfl)
      (fun h => no (fun e he => h.2 _ (List.mem_reverse.mp he)))

theorem safeCon {q es ts t} (args : listRel (Safe.{u} k n c g d) es ts) (build : Builds n c g q ts t) :
    Safe.{u} k n c g d (.con q es) t := by
  intro α s m env le hs he
  have size := build he
  rw [evalCon,quiet,relLength args]
  simp only [size.1,ite_true]
  refine (sequenceSound (revRel args) le hs he).andThen (listClock s env es.reverse)
    (r := True) (fun h e he => h e (List.mem_reverse.mp he)) (fun _ => trivial) ?_
  intro f refs ticks (vs : List Val) typed _ _ values
  have ordered := revRel values
  rw [List.reverse_reverse] at ordered
  obtain ⟨v,run,hv⟩ : ∃ v : Val, buildConv env.c q vs.reverse = some v ∧ Has n c f v t := size.2 ordered
  generalize buildConv env.c q vs.reverse = built at run ⊢
  subst run
  exact .pure typed hv

theorem safeRaise {e t} (body : Safe.{u} k 0 c g d e Texn) : Safe.{u} k n c g d (.raise e) t := by
  intro α s m env le hs he
  rw [evalRaise,quiet]
  refine (body s m env le hs he).andThen (r := False) (unfoldClock s e env).2 False.elim id ?_
  exact fun f refs ticks v typed _ _ hv => .raised f refs ticks v (refl f) typed rfl hv id

theorem safeLog {op a b} (ok : good c) (left : Safe.{u} k 0 c g d a Tbool)
    (right : Safe.{u} k 0 c g d b Tbool) : Safe.{u} k 0 c g d (.log op a b) Tbool := by
  intro α s m env le hs he
  rw [evalLog,quiet]
  refine (left s m env le hs he).andThen (unfoldClock s a env).2 And.left And.right ?_
  intro f refs ticks (v : Val) typed ext less hv
  obtain ⟨x,eq⟩ : ∃ x, asBool (E := Expr) v = some x := boolCanonical ok hv
  generalize asBool v = test at eq ⊢
  subst eq
  cases op <;> cases x <;>
    first | exact right _ f env (Nat.le_trans less le) typed (he.weaken ext) | exact .pure typed hv

theorem safeIf {a b e t} (ok : good c) (test : Safe.{u} k 0 c g d a Tbool)
    (yes : Safe.{u} k 0 c g d b t) (no : Safe.{u} k 0 c g d e t) :
    Safe.{u} k 0 c g d (.ifE a b e) t := by
  intro α s m env le hs he
  rw [evalIf,quiet]
  refine (test s m env le hs he).andThen (unfoldClock s a env).2 And.left And.right ?_
  intro f refs ticks (v : Val) typed ext less hv
  obtain ⟨x,eq⟩ : ∃ x, asBool (E := Expr) v = some x := boolCanonical ok hv
  generalize asBool v = test at eq ⊢
  subst eq
  cases x
  · exact (no _ f env (Nat.le_trans less le) typed (he.weaken ext)).chain (refl f) (fun _ => rfl) And.right
  · exact (yes _ f env (Nat.le_trans less le) typed (he.weaken ext)).chain (refl f) (fun _ => rfl) And.left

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
  case raised f refs ticks v ext typed run hv no =>
    exact .raised f refs ticks v ext typed (by rw [run]; rfl) hv (fun h => no h.1)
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

mutual
theorem safeValue {e t} (ok : ctOK c) (h : Base g d)
    (typed : Typed g (bindTvar n d) e t) (value : isValue e) :
    Safe.{u} k n c g d e t :=
  match typed with
  | .lit => fun s m env _ hs _ => by
    rw [(unfoldClock s _ _).1,layer]
    exact .pure hs (literal _)
  | .var (x := j) len free entry => fun s m env _ hs he => by
    rw [(bindMore h.localOK h.zero n).lookup,(h.lookup j).1] at entry
    obtain ⟨v,hv,ht⟩ := he.2.2.1 _ _ entry
    rw [binderCount h] at free
    rw [(unfoldClock s _ _).1,layer]
    simp only [resolveEq]
    erw [hv]
    exact .pure hs (valueSubst ht len ok free)
  | .fn fa typed => fun s m env _ hs he => by
    rw [binderCount h] at fa
    rw [(unfoldClock s _ _).1,layer]
    exact .pure hs (roll (.closure (Γ := g) (Δ := d) ⟨h.globalOK,h.localOK,h.zero,he.1,he.2,fa,typed⟩))
  | .con free len es entry =>
    safeCon (safeValues ok h es (by simpa only [isValue] using value))
      (buildsNamed (by simpa only [binderCount h] using free) len entry)
  | .tuple es => safeCon (safeValues ok h es (by simpa only [isValue] using value)) (buildsTuple _)
  | .raise .. | .log .. | .ifE .. | .app .. | .letE .. | .letrec .. => by simp only [isValue] at value

theorem safeValues {es ts} (ok : ctOK c) (h : Base g d)
    (typed : TypedList g (bindTvar n d) es ts) (values : ∀ e ∈ es, isValue e) :
    listRel (Safe.{u} k n c g d) es ts :=
  match typed with
  | .nil => True.intro
  | .cons e es => ⟨safeValue ok h e (values _ (.head _)),safeValues ok h es (fun _ m => values _ (.tail _ m))⟩
end

mutual
  theorem Typed.safe {e t d} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
      (h : Base g d) (typed : Typed g d e t) : Safe.{u} k 0 c g d e t :=
    match typed with
    | .lit => safeValue (n := 0) ok.1 h .lit (by simp only [isValue])
    | .var len free entry => safeValue (n := 0) ok.1 h (.var len free entry) (by simp only [isValue])
    | .fn free body => safeValue (n := 0) ok.1 h (.fn free body) (by simp only [isValue])
    | .raise _ e => safeRaise (e.safe ok ih h)
    | .con free len es entry => safeCon (es.safe ok ih h) (buildsNamed (h.zero ▸ free) len entry)
    | .tuple es => safeCon (es.safe ok ih h) (buildsTuple _)
    | .log a b => safeLog ok (a.safe ok ih h) (b.safe ok ih h)
    | .ifE a b e => safeIf ok (a.safe ok ih h) (b.safe ok ih h) (e.safe ok ih h)
    | .app args op free => safeApp ok.1 ih (args.safe ok ih h) op (h.zero ▸ free)
    | .letE bound body =>
      safeLet (bound.safe ok ih h) (body.safe ok ih (h.opt _ (bound.closed h)))
    | .letrec fs body =>
      safeRec h fs (body.safe ok ih (h.vars fs.functions (by simp [h.zero])))

  theorem TypedList.safe {es ts d} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
      (h : Base g d) (typed : TypedList g d es ts) : listRel (Safe.{u} k 0 c g d) es ts :=
    match typed with
    | .nil => True.intro
    | .cons e es => ⟨e.safe ok ih h,es.safe ok ih h⟩
end

theorem soundAt (ok : good c) (k) : SoundAt.{u} c k :=
  Nat.strongRecOn (motive := SoundAt.{u} c) k
    fun _ ih _ _ _ _ h typed => Typed.safe ok ih h typed

theorem TypedList.polymorphic {es ts} (ok : good c) (h : Base g d)
    (typed : TypedList g (bindTvar n d) es ts) (values : n ≠ 0 → ∀ e ∈ es, isValue e) :
    listRel (Safe.{u} k n c g d) es ts :=
  match typed with
  | .nil => True.intro
  | .cons e es =>
    ⟨if z : n = 0 then by subst n; exact soundAt ok k h e
     else safeValue ok.1 h e (values z _ (.head _)),
     es.polymorphic ok h (fun nz _ mem => values nz _ (.tail _ mem))⟩

/-- Expression-list soundness at any clock and binder count.
    The value restriction is required only when generalizing. -/
theorem evaluateSound {es ts} (ok : good c) (h : Base g d) (hs : StoreOK c s.refs m)
    (he : Matches c m env g d) (values : n ≠ 0 → ∀ e ∈ es, isValue e)
    (typed : TypedList g (bindTvar n d) es ts) :
    Checked c m s (∀ e ∈ es, quiet e) (fun f vs => listRel (Has n c f) vs ts) (evaluate s env es) :=
  sequenceSound (typed.polymorphic ok h values) (Nat.le_refl _) hs he

theorem callFreeSound {es ts} (ok : good c) (hg : okEnv g)
    (hs : StoreOK c s.refs m) (he : typeEnv Has c m env g)
    (typed : TypedList g .empty es ts) (q : ∀ e ∈ es, quiet e) :
    ∃ f store vs, storeTypeExtension m f ∧ StoreOK c store f ∧
      evaluate s env es = ({s with refs := store}, .val vs) ∧ listRel (Has 0 c f) vs ts := by
  cases evaluateSound (n := 0) ok (d := .empty) ⟨hg,trivial,rfl⟩ hs he (fun ne => (ne rfl).elim) typed
  case success f refs k vs ext out run hv time =>
    exact ⟨f,refs,vs,ext,out,time q ▸ run,hv⟩
  case raised no => exact (no q).elim
  case timeout no => exact (no q).elim

end Hol2Lean.CakeML.Ref
