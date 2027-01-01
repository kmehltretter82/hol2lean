import Hol2Lean.Candle.Kernel

namespace Hol2Lean.Candle

/-- The four typing rules of holSyntax. -/
inductive HasType : Term → HolType → Prop where
  | var {n a} : HasType (.var n a) a
  | const {n a} : HasType (.const n a) a
  | comb {f x a b} : HasType f (funTy a b) → HasType x a → HasType (.comb f x) b
  | abs {n a t b} : HasType t b → HasType (.abs (.var n a) t) (funTy a b)

def welltyped (t : Term) := ∃ a, HasType t a

private def resultOrDefault : HolType → HolType
  | .tyapp op (_ :: a :: _) => if op = lit "fun" then a else .tyvar (lit "")
  | _ => .tyvar (lit "")

/-- The total auxiliary function from holKernelProof.term_type_def. -/
def termType : Term → HolType
  | .var _ a | .const _ a => a
  | .comb f _ => resultOrDefault (termType f)
  | .abs (.var _ a) t => funTy a (termType t)
  | .abs _ _ => .tyvar (lit "")

/-- On typed terms all three computations agree. The monadic one also
    preserves the complete state, including the oracle. -/
theorem inspectType {t a} (h : HasType t a) :
    typeof t = a ∧ termType t = a ∧ ∀ s, typeOf t s = (.success a, s) :=
  match h with
  | .var | .const => ⟨rfl, rfl, fun _ => rfl⟩
  | @HasType.comb _ _ _ _ hf _ =>
    let ih := inspectType hf
    ⟨congrArg codomain ih.1, congrArg resultOrDefault ih.2.1, fun s =>
      congrArg (fun r => stExBind (fun _ => r) resultTy s) (ih.2.2 s)⟩
  | @HasType.abs _ a _ _ ht =>
    let ih := inspectType ht
    ⟨congrArg (funTy a) ih.1, congrArg (funTy a) ih.2.1, fun s =>
      congrArg (fun r => stExBind (fun _ => r) (fun b => stExReturn (funTy a b)) s)
        (ih.2.2 s)⟩

private def firstBinding : List (α × β) → α → β → Prop
  | [], _, _ => False
  | (x,y) :: rest, k, v => (k = x ∧ v = y) ∨ (k ≠ x ∧ firstBinding rest k v)

/-- An extensional finite map. An association list witnesses finiteness
    without making its order or shadowed bindings observable. -/
def FMap (α : Type u) (β : Type v) :=
  {p : α → β → Prop // ∃ xs : List (α × β), p = firstBinding xs}

def alistToFmap (xs : List (α × β)) : FMap α β := ⟨firstBinding xs, xs, rfl⟩

instance : Inhabited (FMap α β) := ⟨alistToFmap []⟩

abbrev TySig := FMap MLString Nat
abbrev Signature := TySig × FMap MLString HolType
abbrev Theory := Signature × (Term → Prop)

inductive TypeOk (tys : TySig) : HolType → Prop where
  | var {n} : TypeOk tys (.tyvar n)
  | app {n args} : tys.val n args.length →
      (∀ a ∈ args, TypeOk tys a) → TypeOk tys (.tyapp n args)

def eqScheme := let a := HolType.tyvar (lit "A"); funTy a (funTy a boolTy)

def StdSig (sig : Signature) : Prop :=
  sig.1.val (lit "fun") 2 ∧ sig.1.val (lit "bool") 0 ∧ sig.2.val (lit "=") eqScheme

def substVar (v : MLString) : List (HolType × HolType) → HolType
  | [] => .tyvar v
  | (a,.tyvar n) :: rest => if v = n then a else substVar v rest
  | (_,.tyapp ..) :: rest => substVar v rest

mutual
  def typeSubst (σ : List (HolType × HolType)) : HolType → HolType
    | .tyvar v => substVar v σ
    | .tyapp op args => .tyapp op (typeSubstList σ args)

  def typeSubstList (σ : List (HolType × HolType)) : List HolType → List HolType
    | [] => []
    | a :: as => typeSubst σ a :: typeSubstList σ as
end

/-- The four clauses of holSyntax.term_ok_def. -/
inductive TermOk (sig : Signature) : Term → Prop where
  | var {n a} : TypeOk sig.1 a → TermOk sig (.var n a)
  | const {n a scheme} : sig.2.val n scheme → TypeOk sig.1 a →
      (∃ i, a = typeSubst i scheme) → TermOk sig (.const n a)
  | comb {f x} : TermOk sig f → TermOk sig x → welltyped (.comb f x) →
      TermOk sig (.comb f x)
  | abs {n a t} : TypeOk sig.1 a → TermOk sig t → TermOk sig (.abs (.var n a) t)

def TheoryOk (thy : Theory) : Prop :=
  (∀ n ty, thy.1.2.val n ty → TypeOk thy.1.1 ty) ∧
  (∀ p, thy.2 p → TermOk thy.1 p ∧ HasType p boolTy) ∧ StdSig thy.1

theorem TypeOk.cod {tys : TySig} : ∀ {a}, TypeOk tys a → TypeOk tys (codomain a)
  | .tyvar _, h | .tyapp _ [], h | .tyapp _ [_], h => h
  | .tyapp _ (_ :: b :: _), .app _ hs => hs b (List.mem_cons_of_mem _ List.mem_cons_self)

theorem TypeOk.arr {tys : TySig} (h : tys.val (lit "fun") 2)
    {a b} (ha : TypeOk tys a) (hb : TypeOk tys b) : TypeOk tys (funTy a b) :=
  .app h fun _ hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ ha)
    (fun hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hb) (fun h => nomatch h))

theorem TermOk.inspect {sig : Signature} (std : StdSig sig) :
    ∀ {t}, TermOk sig t → HasType t (typeof t) ∧ TypeOk sig.1 (typeof t)
  | _, .var ha => ⟨.var, ha⟩
  | _, .const _ ha _ => ⟨.const, ha⟩
  | _, .comb hf _ ht =>
    ⟨ht.elim (fun _ typed => (inspectType typed).1.symm ▸ typed), (inspect std hf).2.cod⟩
  | _, .abs ha ht =>
    let ih := inspect std ht
    ⟨.abs ih.1, TypeOk.arr std.1 ha ih.2⟩

theorem equationOk {sig : Signature} (std : StdSig sig) {x y : Term}
    (hx : TermOk sig x) (hy : TermOk sig y) (e : typeof x = typeof y) :
    TermOk sig (equation x y) :=
  let tx := hx.inspect std
  let ty := hy.inspect std
  let hb : TypeOk sig.1 boolTy := .app std.2.1 (fun _ h => nomatch h)
  let he : TermOk sig (equal (typeof x)) :=
    .const std.2.2 (TypeOk.arr std.1 tx.2 (TypeOk.arr std.1 tx.2 hb))
      ⟨[(typeof x, .tyvar (lit "A"))], by simp [eqScheme, funTy, boolTy, typeSubst, typeSubstList, substVar]⟩
  .comb (.comb he hx ⟨_, .comb .const tx.1⟩) hy
    ⟨boolTy, .comb (.comb .const tx.1) (e.symm ▸ ty.1)⟩

theorem bindSuccess {op : M σ α ε} {s : σ} {a : α} (h : op s = (.success a, s))
    (f : α → M σ β ε) : stExBind op f s = f a s :=
  congrArg (fun r => stExBind (fun _ => r) f s) h

theorem safeMkEq_result {x : Term} (hx : HasType x (typeof x)) (y : Term) (s : Refs) :
    safeMkEq x y s = (.success (equation x y), s) :=
  bindSuccess (op := typeOf x) ((inspectType hx).2.2 s)
    (fun a => stExReturn (Term.comb (.comb (equal a) x) y))

/-- The state and result clauses used by the OpenTheory import of
    holKernelProof.safe_mk_eq_thm. -/
theorem safeMkEq_spec {sig : Signature} (std : StdSig sig)
    {x y : Term} {s s' : Refs} {r : Exc Term HolExn}
    (run : safeMkEq x y s = (r, s')) (hx : TermOk sig x) (hy : TermOk sig y)
    (e : typeof x = typeof y) :
    s' = s ∧ (∀ t, r ≠ .failure t) ∧
      ∀ t, r = .success t → t = .comb (.comb (equal (termType x)) x) y ∧ TermOk sig t :=
  let typed := (hx.inspect std).1
  let h := (safeMkEq_result typed y s).symm.trans run
  let hr := congrArg Prod.fst h
  ⟨(congrArg Prod.snd h).symm,
    (fun _ hf => nomatch hr.trans hf),
    fun _ hs =>
      let ht := Exc.success.inj (hr.trans hs)
      ⟨ht.symm.trans (congrArg (fun a => Term.comb (.comb (equal a) x) y)
        (inspectType typed).2.1.symm), ht ▸ equationOk std hx hy e⟩⟩

/-- A stronger operational consequence, independent of the derivability
    relation. Every well-typed input produces the expected empty sequent. -/
theorem REFL_result {t : Term} (ht : welltyped t) (s : Refs) :
    REFL t s = (.success (.sequent [] (equation t t)), s) :=
  ht.elim fun _ h => bindSuccess (op := safeMkEq t t)
    (safeMkEq_result ((inspectType h).1.symm ▸ h) t s) (fun q => stExReturn (Thm.sequent [] q))

end Hol2Lean.Candle
