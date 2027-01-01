import Hol2Lean.Candle.Typing

/- The imported proof projects the reflexivity rule from a conjunction.
   Its other conjuncts mention substitution, alpha conversion, and hypothesis
   operations. Keep those functions as parameters. No laws for them are
   required by the reflexivity proof. -/
namespace Hol2Lean.Candle

structure SyntaxOps where
  freeIn : Term → Term → Prop
  aconv : Term → Term → Prop
  union : List Term → List Term → List Term
  remove : Term → List Term → List Term
  image : (Term → Term) → List Term → List Term
  vsubst : List (Term × Term) → Term → Term
  inst : List (HolType × HolType) → Term → Term
  tvars : Term → List MLString
  sortNames : List MLString → List MLString

structure Operations extends SyntaxOps where
  extendsCtxt : Context → Context → Prop

instance : Coe Operations SyntaxOps := ⟨Operations.toSyntaxOps⟩

/-- The ten clauses of holSyntax.proves. The middle argument is the pair
    of theory and hypothesis list, just as in the HOL4 relation. -/
inductive Proves (o : SyntaxOps) : Theory × List Term → Term → Prop where
  | abs {x ty thy h l r} :
      (¬∃ t ∈ h, o.freeIn (.var x ty) t) → TypeOk thy.1.1 ty →
      Proves o (thy, h) (equation l r) →
      Proves o (thy, h) (equation (.abs (.var x ty) l) (.abs (.var x ty) r))
  | assume {thy p} : TheoryOk thy → HasType p boolTy → TermOk thy.1 p →
      Proves o (thy, [p]) p
  | beta {thy x ty t} : TheoryOk thy → TypeOk thy.1.1 ty → TermOk thy.1 t →
      Proves o (thy, []) (equation (.comb (.abs (.var x ty) t) (.var x ty)) t)
  | deductAntisym {thy h₁ h₂ c₁ c₂} :
      Proves o (thy, h₁) c₁ → Proves o (thy, h₂) c₂ →
      Proves o (thy, o.union (o.remove c₂ h₁) (o.remove c₁ h₂)) (equation c₁ c₂)
  | eqMp {thy h₁ h₂ p p' q} :
      Proves o (thy, h₁) (equation p q) → Proves o (thy, h₂) p' → o.aconv p p' →
      Proves o (thy, o.union h₁ h₂) q
  | inst {thy : Theory} {h c ilist} :
      (∀ s s', (s', s) ∈ ilist → ∃ x ty, s = Term.var x ty ∧ HasType s' ty ∧
        TermOk thy.1 s') → Proves o (thy, h) c →
      Proves o (thy, o.image (o.vsubst ilist) h) (o.vsubst ilist c)
  | instType {thy : Theory} {h c} {i : List (HolType × HolType)} :
      (∀ a ∈ i.map Prod.fst, TypeOk thy.1.1 a) → Proves o (thy, h) c →
      Proves o (thy, o.image (o.inst i) h) (o.inst i c)
  | mkComb {thy h₁ h₂ l₁ l₂ r₁ r₂} :
      Proves o (thy, h₁) (equation l₁ r₁) → Proves o (thy, h₂) (equation l₂ r₂) →
      welltyped (.comb l₁ l₂) →
      Proves o (thy, o.union h₁ h₂) (equation (.comb l₁ l₂) (.comb r₁ r₂))
  | refl {thy t} : TheoryOk thy → TermOk thy.1 t →
      Proves o (thy, []) (equation t t)
  | axioms {thy c} : TheoryOk thy → thy.2 c → Proves o (thy, []) c

def domain : HolType → HolType
  | .tyapp _ (a :: _) => a
  | t => t

def typesOfUpd (o : SyntaxOps) : Update → List (MLString × Nat)
  | .typeDefn name pred _ _ => [(name, (o.tvars pred).length)]
  | .newType name arity => [(name, arity)]
  | _ => []

def absType (o : SyntaxOps) (name : MLString) (pred : Term) : HolType :=
  .tyapp name ((o.sortNames (o.tvars pred)).map HolType.tyvar)

def constsOfUpd (o : SyntaxOps) : Update → List (MLString × HolType)
  | .constSpec eqs _ => eqs.map fun (n,t) => (n, typeof t)
  | .typeDefn name pred a r =>
    let ty := absType o name pred
    let rep := domain (typeof pred)
    [(a, funTy rep ty), (r, funTy ty rep)]
  | .newConst name ty => [(name, ty)]
  | _ => []

def axextsOfUpd : Update → List Term
  | .newAxiom p => [p]
  | _ => []

def conextsOfUpd (o : SyntaxOps) : Update → List Term
  | .constSpec eqs prop =>
    let i := eqs.map fun (s,t) => (Term.const s (typeof t), Term.var s (typeof t))
    [o.vsubst i prop]
  | .typeDefn name pred absName repName =>
    let aty := absType o name pred
    let rty := domain (typeof pred)
    let abs := Term.const absName (funTy rty aty)
    let rep := Term.const repName (funTy aty rty)
    let a := Term.var (lit "a") aty
    let r := Term.var (lit "r") rty
    [equation (.comb abs (.comb rep a)) a,
     equation (.comb pred r) (equation (.comb rep (.comb abs r)) r)]
  | _ => []

def typeList (o : SyntaxOps) (c : Context) := (c.map (typesOfUpd o)).flatten
def constList (o : SyntaxOps) (c : Context) := (c.map (constsOfUpd o)).flatten
def sigOf (o : SyntaxOps) (c : Context) : Signature :=
  (alistToFmap (typeList o c), alistToFmap (constList o c))

def thyOf (o : SyntaxOps) (c : Context) : Theory :=
  (sigOf o c, fun t => t ∈ (c.map fun u => axextsOfUpd u ++ conextsOfUpd o u).flatten)

def initCtxt : Context :=
  [.newConst (lit "=") eqScheme, .newType (lit "bool") 0, .newType (lit "fun") 2]

def TYPE (o : SyntaxOps) (c : Context) := TypeOk (sigOf o c).1
def TERM (o : SyntaxOps) (c : Context) := TermOk (sigOf o c)
def CONTEXT (o : Operations) (c : Context) := o.extendsCtxt c initCtxt

def THM (o : Operations) (c : Context) : Thm → Prop
  | .sequent hs t => Proves o (thyOf o c, hs) t

def liftTm := Thm.sequent []
def STATE (o : Operations) (c : Context) (s : Refs) : Prop :=
  c = s.context ∧ CONTEXT o c ∧ s.typeConstants = typeList o c ∧
    s.termConstants = constList o c ∧ s.axioms = (c.map axextsOfUpd).flatten.map liftTm

/-- The well-formedness obligation for the context extension relation.
    It has the exact direction of holSyntaxExtra.extends_theory_ok. -/
def PreservesTheory (o : Operations) : Prop :=
  ∀ c d, o.extendsCtxt d c → TheoryOk (thyOf o c) → TheoryOk (thyOf o d)

private theorem initEntry (o : Operations) {n a} :
    (sigOf o initCtxt).2.val n a → a = eqScheme
  | .inl ⟨_, e⟩ => e
  | .inr ⟨_, h⟩ => nomatch h

theorem initTheoryOk (o : Operations) : TheoryOk (thyOf o initCtxt) :=
  let std : StdSig (sigOf o initCtxt) :=
    ⟨.inr ⟨by decide, .inl ⟨rfl,rfl⟩⟩, .inl ⟨rfl,rfl⟩, .inl ⟨rfl,rfl⟩⟩
  let hb : TYPE o initCtxt boolTy := .app std.2.1 (fun _ h => nomatch h)
  let he : TYPE o initCtxt eqScheme :=
    TypeOk.arr std.1 .var (TypeOk.arr std.1 .var hb)
  ⟨fun _ _ h => (initEntry o h).symm ▸ he, (fun _ h => nomatch h), std⟩

/-- An independent execution check. The derivability conclusion follows
    from the ninth constructor alone, even for an arbitrary state. -/
theorem derivesREFL {o : Operations} {defs : Context} {t : Term}
    (ok : TheoryOk (thyOf o defs)) (ht : TERM o defs t) (s : Refs) :
    REFL t s = (.success (.sequent [] (equation t t)), s) ∧
      THM o defs (.sequent [] (equation t t)) :=
  ⟨REFL_result ⟨_, (TermOk.inspect ok.2.2 ht).1⟩ s, Proves.refl ok ht⟩

end Hol2Lean.Candle
