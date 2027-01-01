import Hol2Lean.Candle.Renaming
import Hol2Lean.Candle.TypeSubst

/- holSyntax.INST_CORE. The environment is a stack of pairs of old
   and instantiated variables. A clash travels to the binder that
   caused it. Only that binder is renamed before retrying its body. -/
namespace Hol2Lean.Candle.Standard

inductive Result (α : Type u) where
  | clash (w : α)
  | result (u : α)

/-- RESULT is only specified on successful outcomes in holSyntaxLib.
    Below we prove that INST on valid inputs always selects that case. -/
def Result.value : Result α → α
  | .result u | .clash u => u

abbrev InstResult := Result Term

def after (i : TySub) (x : MLString) (a : HolType) := Term.var x (typeSubst i a)

def push (i : TySub) (e : Bindings) (x : MLString) (a : HolType) :=
  (Term.var x a, after i x a) :: e

def Matches (i : TySub) (e : Bindings) (x : MLString) (a : HolType) :=
  lookup (after i x a) (.var x a) e = .var x a

instance (i e x a) : Decidable (Matches i e x a) :=
  decEq (lookup (after i x a) (.var x a) e) (.var x a)

def instVar (i : TySub) (e : Bindings) (x a) :=
  if Matches i e x a then Result.result (after i x a) else .clash (after i x a)

def instApp : InstResult → InstResult → InstResult
  | .clash w, _ | .result _, .clash w => .clash w
  | .result f, .result x => .result (.comb f x)

def wrap (v : Term) : InstResult → InstResult
  | .result t => .result (.abs v t)
  | .clash w => .clash w

def instAbs (i : TySub) (x : MLString) (a : HolType) (first : InstResult)
    (root : Unit → InstResult) (retry : MLString → InstResult) : InstResult :=
  match first with
  | .result t => .result (.abs (after i x a) t)
  | .clash w =>
    if w = after i x a then
      let y := variant (root ()).value x (typeSubst i a)
      wrap (after i y a) (retry y)
    else .clash w

def instCore (i : TySub) (e : Bindings) : Term → InstResult
  | .var n a => instVar i e n a
  | .const n a => .result (.const n (typeSubst i a))
  | .comb f x => instApp (instCore i e f) (instCore i e x)
  | .abs v t =>
    let x := (destVar v).1
    let a := (destVar v).2
    instAbs i x a (instCore i ((v, after i x a) :: e) t) (fun _ => instCore i [] t)
      (fun y => instCore i (push i e y a) (rename x y a t))
termination_by t => depth t
decreasing_by
  all_goals simp [depth, renameDepth, Nat.lt_succ_iff, Nat.le_max_left, Nat.le_max_right]

def inst (i : TySub) (t : Term) : Term := (instCore i [] t).value

private theorem pushed (i e x a) : Matches i (push i e x a) x a :=
  ite_eq_left rfl

private theorem skipped {i e x a n b} (neq : after i x a ≠ after i n b) :
    Matches i (push i e x a) n b ↔ Matches i e n b :=
  let step : lookup (after i n b) (.var n b) (push i e x a) =
      lookup (after i n b) (.var n b) e := ite_eq_right neq
  ⟨step.symm.trans, step.trans⟩

private theorem pop {i e x a n b} (ne : Term.var x a ≠ .var n b)
    (h : Matches i (push i e x a) n b) :
    Matches i e n b ∧ after i x a ≠ after i n b :=
  let neq : after i x a ≠ after i n b := fun he =>
    let step : lookup (after i n b) (.var n b) (push i e x a) = .var x a := ite_eq_left he
    ne (step.symm.trans h)
  ⟨(skipped neq).mp h, neq⟩

private theorem afterNe {i x a n b} (h : after i x a ≠ after i n b) :
    Term.var x a ≠ .var n b :=
  fun e => h (congrArg (fun v => after i (destVar v).1 (destVar v).2) e)

private def Carries (i : TySub) (e : Bindings) (t u : Term) :=
  ∀ n b, freeIn (.var n b) t → Matches i e n b ∧ freeIn (after i n b) u

/-- A clash identifies a specific free variable whose new type would
    cause capture. A success carries all free variables to the result. -/
private inductive Checked (sig : Signature) (i : TySub) (e : Bindings)
    (t : Term) (a : HolType) : InstResult → Prop where
  | clash {n b} : freeIn (.var n b) t → ¬Matches i e n b →
      Checked sig i e t a (.clash (after i n b))
  | result {u} : Typed sig u (typeSubst i a) → Carries i e t u →
      Checked sig i e t a (.result u)

private theorem checkedVar {sig i n a} (e) (h : TypeOk sig.1 (typeSubst i a)) :
    Checked sig i e (.var n a) a (instVar i e n a) :=
  if m : Matches i e n a then
    let eq : instVar i e n a = .result (after i n a) := ite_eq_left m
    eq.symm ▸ Checked.result ⟨.var h,.var⟩ (fun _ _ f =>
      match (show Term.var n a = _ from f) with
      | rfl => ⟨m,rfl⟩)
  else
    let eq : instVar i e n a = .clash (after i n a) := ite_eq_right m
    eq.symm ▸ Checked.clash rfl m

private theorem checkedApp {sig i e f x a b rf rx}
    (hf : Checked sig i e f (funTy a b) rf) (hx : Checked sig i e x a rx) :
    Checked sig i e (.comb f x) b (instApp rf rx) :=
  match hf, hx with
  | .clash h bad, _ => .clash (.inl h) bad
  | .result .., .clash h bad => .clash (.inr h) bad
  | .result tf cf, .result tx cx =>
    .result (tf.comb tx) fun n d h =>
      h.elim
        (fun hf => let m := cf n d hf; ⟨m.1,.inl m.2⟩)
        (fun hx => let m := cx n d hx; ⟨m.1,.inr m.2⟩)

private theorem checkedBinder {sig i e x y a t s b u}
    (h : TypeOk sig.1 (typeSubst i a)) (ht : Typed sig u (typeSubst i b))
    (ok : Carries i (push i e y a) s u)
    (keep : ∀ n d, freeIn (.var n d) (.abs (.var x a) t) →
      freeIn (.var n d) (.abs (.var y a) s)) :
    Checked sig i e (.abs (.var x a) t) (funTy a b) (.result (.abs (after i y a) u)) :=
  .result (ht.abs y h) fun n d f =>
    let old := keep n d f
    let m := ok n d old.2
    let unbound := pop old.1 m.1
    ⟨unbound.1,unbound.2,m.2⟩

private theorem renameFree {x y a t b n d}
    (ht : HasType t b) (ne : Term.var y a ≠ .var n d) :
    freeIn (.var n d) (rename x y a t) ↔ freeIn (.var n d) (.abs (.var x a) t) :=
  let i : Bindings := [(.var y a,.var x a)]
  let empty : Renaming [] := fun _ h => nomatch h
  let ren := freeRename n d ht (empty.cons y a (.var x a))
  let source : ∀ v, lookup v v i = .var n d → Term.var x a ≠ v ∧ v = .var n d :=
    fun v h =>
      if e : Term.var x a = v then
        let hit : lookup v v i = .var y a := ite_eq_left e
        False.elim (ne (hit.symm.trans h))
      else
        let miss : lookup v v i = v := ite_eq_right e
        ⟨e,miss.symm.trans h⟩
  ⟨fun f => (ren.mp f).elim fun _ hx => hx.elim fun _ m =>
    let p := source _ m.2
    p.2 ▸ And.intro p.1 m.1,
   fun f => ren.mpr ⟨n,d,f.2,ite_eq_right f.1⟩⟩

private theorem checkedRetry {sig i e x y a t b r}
    (ht : HasType t b) (ha : TypeOk sig.1 (typeSubst i a))
    (fresh : ∀ n d, freeIn (.var n d) t → after i y a ≠ after i n d)
    (retry : Checked sig i (push i e y a) (rename x y a t) b r) :
    Checked sig i e (.abs (.var x a) t) (funTy a b) (wrap (after i y a) r) :=
  match retry with
  | @Checked.clash _ _ _ _ _ n d f bad =>
    let ne : Term.var y a ≠ .var n d := fun he =>
      match he with
      | rfl => bad (pushed i e y a)
    let src := (renameFree ht ne).mp f
    .clash src fun h => bad ((skipped (fresh n d src.2)).mpr h)
  | .result h ok =>
    checkedBinder ha h ok fun n d f =>
      let ne := afterNe (fresh n d f.2)
      ⟨ne,(renameFree ht ne).mpr f⟩

private theorem rootSuccess {sig i t b r} (h : Checked sig i [] t b r) :
    Typed sig r.value (typeSubst i b) ∧ Carries i [] t r.value :=
  match h with
  | .clash _ bad => False.elim (bad rfl)
  | .result ht ok => ⟨ht,ok⟩

private theorem checkedAbs {sig i e x a t b first} {root : Unit → InstResult}
    {retry : MLString → InstResult} (ht : HasType t b) (ha : TypeOk sig.1 (typeSubst i a))
    (step : Checked sig i (push i e x a) t b first)
    (initial : Checked sig i [] t b (root ()))
    (again : ∀ y, Checked sig i (push i e y a) (rename x y a t) b (retry y)) :
    Checked sig i e (.abs (.var x a) t) (funTy a b) (instAbs i x a first root retry) :=
  match step with
  | .result h ok => checkedBinder ha h ok (fun _ _ => id)
  | @Checked.clash _ _ _ _ _ n d f bad =>
    let w := after i n d
    if he : w = after i x a then
      let u := (root ()).value
      let y := variant u x (typeSubst i a)
      let fresh : ∀ m c, freeIn (.var m c) t → after i y a ≠ after i m c :=
        fun m c hm eq => variantFresh u x (typeSubst i a)
          (Eq.mpr (congrArg (fun z => freeIn z u) eq) ((rootSuccess initial).2 m c hm).2)
      let eq : instAbs i x a (.clash w) root retry =
          wrap (after i y a) (retry y) := ite_eq_left he
      eq.symm ▸ checkedRetry ht ha fresh (again y)
    else
      let eq : instAbs i x a (.clash w) root retry = .clash w := ite_eq_right he
      eq.symm ▸ Checked.clash ⟨afterNe (Ne.symm he),f⟩
        (fun m => bad ((skipped (Ne.symm he)).mpr m))

private theorem checkedCore {sig i} (good : GoodTypes sig.1 i) :
    ∀ {t a}, HasType t a → TermOk sig t → ∀ e, Checked sig i e t a (instCore i e t)
  | _, _, @HasType.var n a, .var h, e =>
    (instCore.eq_1 i e n a).symm ▸ checkedVar e (typeSubstOk good h)
  | _, _, @HasType.const n a, h, e =>
    (instCore.eq_2 i e n a).symm ▸
      Checked.result (constSubst good h) (fun _ _ f => nomatch f)
  | _, _, @HasType.comb f x _ _ hf hx, .comb tf tx _, e =>
    (instCore.eq_3 i e f x).symm ▸
      checkedApp (checkedCore good hf tf e) (checkedCore good hx tx e)
  | _, _, @HasType.abs n a t b ht, .abs ha ok, e =>
    let empty : Good sig [] := fun _ _ h => nomatch h
    let retry := fun y => substTyped ht ok (empty.rename n y ha)
    (instCore.eq_4 i e (.var n a) t).symm ▸
      checkedAbs ht (typeSubstOk good ha) (checkedCore good ht ok (push i e n a))
        (checkedCore good ht ok []) (fun y =>
          checkedCore good (t := rename n y a t) (retry y).2 (retry y).1 (push i e y a))
termination_by t => depth t
decreasing_by
  all_goals simp [depth, renameDepth, Nat.lt_succ_iff, Nat.le_max_left, Nat.le_max_right]

/-- A successful instantiation is well typed, and every free variable of the
    input appears in it with its new type. -/
theorem instCarries {sig i e t a u} (good : GoodTypes sig.1 i) (h : Typed sig t a)
    (run : instCore i e t = .result u) : Typed sig u (typeSubst i a) ∧
      ∀ n b, freeIn (.var n b) t → Matches i e n b ∧ freeIn (after i n b) u := by
  have c := checkedCore good h.2 h.1 e
  rw [run] at c
  cases c with
  | result ty free => exact ⟨ty,free⟩

theorem instTyped {sig i t a} (good : GoodTypes sig.1 i) (h : Typed sig t a) :
    Typed sig (inst i t) (typeSubst i a) :=
  (rootSuccess (checkedCore good h.2 h.1 [])).1

theorem instSuccess {sig i t a} (good : GoodTypes sig.1 i) (h : Typed sig t a) :
    instCore i [] t = .result (inst i t) :=
  let step : ∀ {r}, Checked sig i [] t a r → r = .result r.value :=
    fun h => match h with
    | .clash _ bad => False.elim (bad rfl)
    | .result .. => rfl
  step (checkedCore good h.2 h.1 [])

end Hol2Lean.Candle.Standard
