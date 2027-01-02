import Hol2Lean.CakeML.Progress

namespace Hol2Lean.CakeML.Ref
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env} {s : State α}

variable {k n : Nat}

theorem safeApp {es ts op t} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
    (args : listRel (Safe.{u} k 0 c g d) es ts) (hop : typeOp op ts t) (free : checkFree 0 [] t) :
    Safe.{u} k 0 c g d (.app op es) t := by
  intro α s m env le hs he
  rw [evalApp,quiet]
  cases sequenceSound (revRel args) le hs he
  case success f s' vs ext typed nt ne run values time =>
    have lt := listClock s env es.reverse
    rw [run] at lt ⊢
    have ordered := revRel values
    rw [List.reverse_reverse] at ordered
    have call := dispatchSound (s := s') ok ih (Nat.le_trans lt le) typed hop free ordered
    exact Checked.chain call ext nt ne (fun h => time (fun e he => h.2 _ (List.mem_reverse.mp he))) And.left
  case raised f s' x ext typed nt ne run hx no =>
    exact .raised f s' x ext typed nt ne (by rw [run]; rfl) hx
      (fun h => no (fun e he => h.2 _ (List.mem_reverse.mp he)))
  case stopped f s' a ext typed nt ne fine run no =>
    exact .stopped f s' a ext typed nt ne fine (by rw [run]; rfl)
      (fun h => no (fun e he => h.2 _ (List.mem_reverse.mp he)))

theorem safeCon {q es ts t} (args : listRel (Safe.{u} k n c g d) es ts) (build : Builds n c g q ts t) :
    Safe.{u} k n c g d (.con q es) t := by
  intro α s m env le hs he
  have size := build he
  rw [evalCon,quiet,relLength args]
  simp only [size.1,ite_true]
  refine (sequenceSound (revRel args) le hs he).andThen (listClock s env es.reverse)
    (r := True) (fun h e he => h e (List.mem_reverse.mp he)) (fun _ => trivial) ?_
  intro f s' (vs : List Val) typed _ _ values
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
  exact fun f s' v typed _ _ hv => .raised f s' v (refl f) typed rfl rfl rfl hv id

theorem safeLog {op a b} (ok : good c) (left : Safe.{u} k 0 c g d a Tbool)
    (right : Safe.{u} k 0 c g d b Tbool) : Safe.{u} k 0 c g d (.log op a b) Tbool := by
  intro α s m env le hs he
  rw [evalLog,quiet]
  refine (left s m env le hs he).andThen (unfoldClock s a env).2 And.left And.right ?_
  intro f s' (v : Val) typed ext less hv
  obtain ⟨x,eq⟩ : ∃ x, asBool (E := Expr) v = some x := boolCanonical ok.1 ok.2.1 hv
  generalize asBool v = test at eq ⊢
  subst eq
  cases op <;> cases x <;>
    first | exact right s' f env (Nat.le_trans less le) typed (he.weaken ext) | exact .pure typed hv

theorem safeIf {a b e t} (ok : good c) (test : Safe.{u} k 0 c g d a Tbool)
    (yes : Safe.{u} k 0 c g d b t) (no : Safe.{u} k 0 c g d e t) :
    Safe.{u} k 0 c g d (.ifE a b e) t := by
  intro α s m env le hs he
  rw [evalIf,quiet]
  refine (test s m env le hs he).andThen (unfoldClock s a env).2 And.left And.right ?_
  intro f s' (v : Val) typed ext less hv
  obtain ⟨x,eq⟩ : ∃ x, asBool (E := Expr) v = some x := boolCanonical ok.1 ok.2.1 hv
  generalize asBool v = test at eq ⊢
  subst eq
  cases x
  · exact (no s' f env (Nat.le_trans less le) typed (he.weaken ext)).chain (refl f) rfl rfl (fun _ => rfl) And.right
  · exact (yes s' f env (Nat.le_trans less le) typed (he.weaken ext)).chain (refl f) rfl rfl (fun _ => rfl) And.left

theorem safeLet {x a b e body} (bound : Safe.{u} k 0 c g d e a)
    (tail : Safe.{u} k 0 c g (optBind x 0 a d) body b) :
    Safe.{u} k 0 c g d (.letE x e body) b := by
  intro α s m env le hs he
  rw [(unfoldClock s _ _).1,layer,quiet]
  simp only [← evalFixed]
  cases bound s m env le hs he
  case success f s' v ext typed nt ne run hv time =>
    have lt := (unfoldClock s e env).2
    rw [run] at lt ⊢
    exact Checked.chain (tail s' f _
      (Nat.le_trans lt le) typed ((he.weaken ext).opt x hv)) ext nt ne (fun h => time h.1) And.right
  case raised f s' v ext typed nt ne run hv no =>
    exact .raised f s' v ext typed nt ne (by rw [run]; rfl) hv (fun h => no h.1)
  case stopped f s' a ext typed nt ne fine run no =>
    exact .stopped f s' a ext typed nt ne fine (by rw [run]; rfl) (fun h => no h.1)

theorem safeRec {fs bs body t} (h : Base g d) (funcs : TypedFuns g (bindVars 0 bs d) fs bs)
    (tail : Safe.{u} k 0 c g (bindVars 0 bs d) body t) : Safe.{u} k 0 c g d (.letrec fs body) t := by
  intro α s m env le hs he
  have nd := (functionNames funcs.functions).1
  rw [(unfoldClock s _ _).1,layer,quiet]
  simp only [← evalFixed]
  erw [ite_eq_left nd]
  exact tail s m _ le hs (recursiveMatch h he funcs.functions nd)

theorem safeTyped {e a t} (body : Safe.{u} k n c g d e t) : Safe.{u} k n c g d (.typed e a) t := by
  intro α s m env le hs he
  rw [evalTyped,quiet]
  exact body s m env le hs he

theorem safeLocated {e l t} (body : Safe.{u} k n c g d e t) : Safe.{u} k n c g d (.located e l) t := by
  intro α s m env le hs he
  rw [evalLocated,quiet]
  exact body s m env le hs he

theorem safeOpen {path o e t} (entry : openTypes path g = some o)
    (body : Safe.{u} k n c (extendTypes o g) (mask (hides o.v) d) e t) : Safe.{u} k n c g d (.openE path e) t := by
  intro α s m env le hs he
  obtain ⟨inner,found,he⟩ := he.opened entry
  rw [evalOpen,quiet,found]
  exact body s m _ le hs he

theorem safeAssert {e shape t} (ok : good c) (typed : typeShape 0 g shape t) (body : Safe.{u} k 0 c g d e t) :
    Safe.{u} k 0 c g d (.assert e shape) t := by
  intro α s m env le hs he
  rw [evalAssert,quiet]
  refine (body s m env le hs he).andThen (unfoldClock s e env).2 id (r := True) (fun _ => trivial) ?_
  intro f s' (v : Val) store ext _ hv
  have holds : checkShape env.c shape v := shapeSound ok.1 ok.2.1 ok.2.2.2 he.1 shape t v typed hv
  rw [ite_eq_left holds]
  exact .pure store hv

/-- Each pattern is typed below n type binders. Guards and bodies are
    monomorphic and safe with the pattern's variables in scope. -/
def RowsSafe.{u} (k n : Nat) (c : Ctors) (g : TypeEnv) (d : Context) (rows : Rows) (a t : Ty) : Prop :=
  ∀ row ∈ rows, ∃ bs, (patNames row.1).Nodup ∧ TypedPat n g row.1 a bs ∧
    (∀ x, row.2.1 = some x → Safe.{u} k 0 c g (bindVars n bs d) x Tbool) ∧
    Safe.{u} k 0 c g (bindVars n bs d) row.2.2 t

theorem RowsSafe.canMatch {rows a t} (rs : RowsSafe.{u} k n c g d rows a t) (ok : good c) {refs : Memory Val}
    (hs : StoreOK c refs m) (he : Matches c m env g d) {v : Val} (hv : Has n c m v a) :
    Ref.canMatch env.c refs (rows.map Prod.fst) v :=
  canMatchSound (List.forall_mem_map.mpr fun row mem => (rs row mem).imp fun _ h => h.2.1) ok.1 he.1 hs hv

/-- The result type is the same for every row. The exception x is raised
    when no row applies. -/
theorem rowsSound {α : Type u} {rows a t} (ok : good c) (rs : RowsSafe.{u} k n c g d rows a t)
    {s : State α} {m : StoreTypes} {v x : Val} (le : s.clock ≤ k) (hs : StoreOK c s.refs m)
    (he : Matches c m env g d) (hv : Has n c m v a) (hx : Has 0 c m x Texn) :
    Checked c m s False (fun f w => Has 0 c f w t) (evalRows rows v x s env) := by
  induction rows generalizing s m with
  | nil =>
    rw [rowsNil]
    exact .raised m s x (refl m) hs rfl rfl rfl hx id
  | cons row rows ih =>
    have rest : RowsSafe.{u} k n c g d rows a t := fun r hr => rs r (.tail _ hr)
    obtain ⟨p,guard,body⟩ := row
    obtain ⟨bs,nd,hp,test,tail⟩ := rs _ (.head _)
    have fits := hp.sound ok.1 he.1 hs hv (b := []) (tb := []) trivial
    rw [List.append_nil] at fits
    cases guard with
    | none =>
      rw [rowsPlain,ite_eq_left nd]
      rcases fits with miss | ⟨b,hit,hb⟩
      · rw [miss]
        exact ih rest le hs he hv hx
      · rw [hit]
        exact (tail s m _ le hs (he.binds hb)).chain (refl m) rfl rfl False.elim False.elim
    | some guard =>
      rw [rowsGuard,ite_eq_left nd]
      rcases fits with miss | ⟨b,hit,hb⟩
      · rw [miss]
        exact ih rest le hs he hv hx
      rw [hit]
      refine (test guard rfl s m _ le hs (he.binds hb)).andThen (unfoldClock s guard _).2
        False.elim (r := False) id ?_
      intro f s' (w : Val) typed ext less hw
      obtain ⟨y,eq⟩ : ∃ y, asBool (E := Expr) w = some y := boolCanonical ok.1 ok.2.1 hw
      have low := Nat.le_trans less le
      change Checked c f s' False (fun f (w : Val) => Has 0 c f w t) _
      generalize asBool w = result at eq ⊢
      subst eq
      cases y
      · dsimp only
        rw [ite_eq_left (rest.canMatch ok typed (he.weaken ext) (keep ext hv))]
        exact ih rest low typed (he.weaken ext) (keep ext hv) (keep ext hx)
      · exact (tail s' f _ low typed ((he.binds hb).weaken ext)).chain (refl f) rfl rfl False.elim False.elim

theorem bindException (ok : good c) : Has n c m bindExn Texn :=
  by refine roll (.con ⟨nofun,?_,?_,ok.2.2.1.1⟩) <;> trivial

theorem safeMat {e rows a t} (ok : good c) (body : Safe.{u} k 0 c g d e a)
    (rs : RowsSafe.{u} k 0 c g d rows a t) : Safe.{u} k 0 c g d (.mat e rows) t := by
  intro α s m env le hs he
  rw [evalMat,quiet]
  refine (body s m env le hs he).andThen (unfoldClock s e env).2 False.elim (r := False) id ?_
  intro f s' v typed ext less hv
  rw [ite_eq_left (rs.canMatch ok typed (he.weaken ext) hv)]
  exact rowsSound ok rs (Nat.le_trans less le) typed (he.weaken ext) hv (bindException ok)

theorem safeHandle {e rows t} (ok : good c) (body : Safe.{u} k 0 c g d e t)
    (rs : RowsSafe.{u} k 0 c g d rows Texn t) : Safe.{u} k 0 c g d (.handle e rows) t := by
  intro α s m env le hs he
  rw [evalHandle,quiet]
  refine (body s m env le hs he).rescue (unfoldClock s e env).2 ?_
  intro f s' v typed ext less hv
  rw [ite_eq_left (rs.canMatch ok typed (he.weaken ext) hv)]
  exact rowsSound ok rs (Nat.le_trans less le) typed (he.weaken ext) hv hv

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
theorem safeValue {g d e t} (ok : ctOK c) (h : Base g d)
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
  | .typed _ _ e => safeTyped (safeValue ok h e (by simpa only [isValue] using value))
  | .located e => safeLocated (safeValue ok h e (by simpa only [isValue] using value))
  | .openE entry e =>
    safeOpen entry (safeValue ok (h.opened entry) (maskBind n ▸ e) (by simpa only [isValue] using value))
  | .raise .. | .log .. | .ifE .. | .app .. | .letE .. | .letrec .. | .mat .. | .handle .. | .assert .. => by
    simp only [isValue] at value

theorem safeValues {g d es ts} (ok : ctOK c) (h : Base g d)
    (typed : TypedList g (bindTvar n d) es ts) (values : ∀ e ∈ es, isValue e) :
    listRel (Safe.{u} k n c g d) es ts :=
  match typed with
  | .nil => True.intro
  | .cons e es => ⟨safeValue ok h e (values _ (.head _)),safeValues ok h es (fun _ m => values _ (.tail _ m))⟩
end

mutual
  theorem Typed.safe {g d e t} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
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
    | .app args op free => safeApp ok ih (args.safe ok ih h) op (h.zero ▸ free)
    | .letE bound body =>
      safeLet (bound.safe ok ih h) (body.safe ok ih (h.opt _ (bound.closed h)))
    | .letrec fs body =>
      safeRec h fs (body.safe ok ih (h.vars fs.functions (by simp [h.zero])))
    | .mat e _ rows => safeMat ok (e.safe ok ih h) (rows.safe ok ih h)
    | .handle e _ rows => safeHandle ok (e.safe ok ih h) (rows.safe ok ih h)
    | .typed _ _ e => safeTyped (e.safe ok ih h)
    | .located e => safeLocated (e.safe ok ih h)
    | .openE entry e => safeOpen entry (e.safe ok ih (h.opened entry))
    | .assert e shape => safeAssert ok (h.zero ▸ shape) (e.safe ok ih h)

  theorem TypedRows.safe {g d rows a t} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
      (h : Base g d) (typed : TypedRows g d rows a t) : RowsSafe.{u} k 0 c g d rows a t :=
    match typed with
    | .nil => nofun
    | .cons (bs := bs) nd p guard e rows =>
      have inner : Base g (bindVars 0 bs d) := h.binds (h.zero ▸ (p.free h.globalOK.2.2).2)
      List.forall_mem_cons.mpr ⟨⟨bs,nd,h.zero ▸ p,fun x hx => (guard x hx).safe ok ih inner,
        e.safe ok ih inner⟩,rows.safe ok ih h⟩

  theorem TypedList.safe {g d es ts} (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l)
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

/-- Soundness of matching for a polymorphic value. Rows are monomorphic, and a
    result without free type binders is also a polymorphic one. -/
theorem evaluateMatchSound {rows a t} {v x : Val} (ok : good c) (h : Base g d) (hs : StoreOK c s.refs m)
    (he : Matches c m env g d) (hv : Has n c m v a) (hx : Has 0 c m x Texn)
    (typed : typePes n n g d rows a t) :
    Checked c m s False (fun f w => Has 0 c f w t) (evalRows rows v x s env) := by
  refine rowsSound ok (fun row mem => ?_) (Nat.le_refl _) hs he hv hx
  obtain ⟨bs,nd,p,guard,body⟩ := typed row mem
  have inner := h.binds (p.free h.globalOK.2.2).2
  exact ⟨bs,nd,p,fun x hx => soundAt ok _ inner (guard x hx),soundAt ok _ inner body⟩

theorem callFreeSound {es ts} (ok : good c) (hg : okEnv g)
    (hs : StoreOK c s.refs m) (he : typeEnv Has c m env g)
    (typed : TypedList g .empty es ts) (q : ∀ e ∈ es, quiet e) :
    ∃ f store vs, storeTypeExtension m f ∧ StoreOK c store f ∧
      evaluate s env es = ({s with refs := store}, .val vs) ∧ listRel (Has 0 c f) vs ts := by
  cases evaluateSound (n := 0) ok (d := .empty) ⟨hg,trivial,rfl⟩ hs he (fun ne => (ne rfl).elim) typed
  case success f s' vs ext out _ _ run hv time =>
    exact ⟨f,s'.refs,vs,ext,out,time q ▸ run,hv⟩
  case raised no => exact (no q).elim
  case stopped no => exact (no q).elim

end Hol2Lean.CakeML.Ref
