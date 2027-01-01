import Tests.CandleKernel
import Hol2Lean.Candle.Extensions

namespace Hol2Lean.Candle.Example
open Standard

-- Use all five kinds of updates. Introduce a type Y, a constant K : Y,
-- a second constant L specified to equal K, a Boolean axiom and a new
-- type with the closed identity predicate on Booleans.
def Y := HolType.tyapp (lit "Y") []
def K := Term.const (lit "K") Y
def L := Term.const (lit "L") Y
def ws : Witnesses := [(lit "L",K)]
def typeContext := Update.newType (lit "Y") 0 :: initCtxt
def constContext := Update.newConst (lit "K") Y :: typeContext
def specContext := Update.constSpec ws (witnessEq (lit "L", K)) :: constContext
def axContext := Update.newAxiom input :: specContext
def context := Update.typeDefn (lit "Z") identity (lit "abs") (lit "rep") :: axContext

private theorem fresh {n : MLString} {α : Type} :
    ∀ {xs : List (MLString × α)}, n ∉ xs.map Prod.fst → Fresh n (alistToFmap xs)
  | [], _ => fun _ h => h
  | (_,_)::xs, h => fun a b => b.elim
    (fun p => h (List.mem_cons.mpr (.inl p.1)))
    (fun p => fresh (xs := xs) (fun m => h (List.mem_cons_of_mem _ m)) a p.2)

private theorem names :
    lit "Y" ∉ (typeList standard initCtxt).map Prod.fst ∧
    lit "K" ∉ (constList standard typeContext).map Prod.fst ∧
    lit "L" ∉ (constList standard constContext).map Prod.fst ∧
    lit "Z" ∉ (typeList standard axContext).map Prod.fst ∧
    lit "abs" ∉ (constList standard axContext).map Prod.fst ∧
    lit "rep" ∉ (constList standard axContext).map Prod.fst ∧
    lit "abs" ≠ lit "rep" ∧ lit "L" ≠ lit "abs" ∧ lit "L" ≠ lit "rep" := by decide

private theorem constExt : Extends constContext initCtxt :=
  let ty := Updates.newType (c := initCtxt) (k := 0) (fresh names.1)
  let ok : TYPE standard typeContext Y := .app (.inl ⟨rfl,rfl⟩) (fun _ m => nomatch m)
  .cons (.newConst (fresh names.2.1) ok) (.cons ty (.refl _))

private theorem specExt : Extends specContext initCtxt :=
  let ok := preservesStandard _ _ constExt (initTheoryOk standard)
  let entry : (sigOf standard constContext).2.val (lit "K") Y := .inl ⟨rfl,rfl⟩
  let ty := ok.1 _ _ entry
  let k : Typed (sigOf standard constContext) K Y :=
    ⟨.const entry ty ⟨[],rfl⟩,.const⟩
  let l : Typed (sigOf standard constContext) (.var (lit "L") Y) Y := ⟨.var ty,.var⟩
  let eq := Typed.equation ok.2.2 l k
  let prop := witnessEq (lit "L",K)
  let vars : ∀ n a, freeIn (.var n a) prop → (n,a) ∈ declarations ws :=
    fun n a h => h.elim
      (fun h => h.elim (fun h => nomatch h) fun h =>
        let e := Term.var.inj (show Term.var (lit "L") Y = .var n a from h)
        let pair : (lit "L",Y) = (n,a) := Prod.ext e.1 e.2
        List.mem_cons.mpr (.inl pair.symm))
      (fun h => nomatch h)
  let closed : Closed K := fun _ _ h => nomatch h
  .cons (.constSpec (.assume ok eq.2 eq.1)
    (fun _ h => (List.mem_singleton.mp h).symm ▸ And.intro closed (fun _ m => m))
    vars (fun _ h => (List.mem_singleton.mp h).symm ▸ fresh names.2.2.1)
    (List.nodup_cons.mpr ⟨(fun h => nomatch h),.nil⟩)) constExt

private theorem inputTyped {sig : Signature} (std : StdSig sig) : Typed sig input boolTy :=
  let hb : TypeOk sig.1 boolTy := .app std.2.1 (fun _ h => nomatch h)
  let var : Typed sig x boolTy := ⟨.var hb,.var⟩
  (var.abs (lit "x") hb).comb var

theorem extended : Extends context initCtxt :=
  let spec := preservesStandard _ _ specExt (initTheoryOk standard)
  let ht := inputTyped spec.2.2
  let ax : Extends axContext initCtxt := .cons (.newAxiom ht.2 ht.1) specExt
  let ok := preservesStandard _ _ ax (initTheoryOk standard)
  let pf : Proves primitives (thyOf primitives axContext, []) input :=
    .axioms ok List.mem_cons_self
  let closed : Closed identity := fun _ _ h => h.1 h.2
  let rest := names.2.2.2
  .cons (.typeDefn pf closed (fresh rest.1) (fresh rest.2.1) (fresh rest.2.2.1)
    rest.2.2.2.1) ax

def goodState (oracle : Nat → Prop) : Refs :=
  ⟨typeList standard context, constList standard context, [liftTm input], context, oracle⟩

theorem valid (oracle : Nat → Prop) : STATE standard context (goodState oracle) :=
  ⟨rfl,extended,rfl,rfl,rfl⟩

def Z := absType primitives (lit "Z") identity
def absConst := Term.const (lit "abs") (funTy boolTy Z)
def repConst := Term.const (lit "rep") (funTy Z boolTy)
def argument := Term.comb repConst (.comb absConst
  (.comb (.abs (.var (lit "y") Y) input) L))

theorem argumentOk : TERM standard context argument :=
  let ok := preservesStandard _ _ extended (initTheoryOk standard)
  let sig := sigOf standard context
  let declared : ∀ {n a}, sig.2.val n a → Typed sig (.const n a) a :=
    fun h => ⟨.const h (ok.1 _ _ h) ⟨[],(typeSubstNil _).symm⟩,.const⟩
  let rest := names.2.2.2.2.2.2
  let l : Typed sig L Y := declared (.inr ⟨rest.2.1,.inr ⟨rest.2.2,.inl ⟨rfl,rfl⟩⟩⟩)
  let a : Typed sig absConst (funTy boolTy Z) := declared (.inl ⟨rfl,rfl⟩)
  let r : Typed sig repConst (funTy Z boolTy) := declared (.inr ⟨Ne.symm rest.1,.inl ⟨rfl,rfl⟩⟩)
  let body := (inputTyped ok.2.2).abs (lit "y") (l.1.inspect ok.2.2).2
  (r.comb (a.comb (body.comb l))).1

-- Exercise capture avoidance, including a type-instantiation clash that
-- disappears only after the offending binder has been renamed.
run_cmd do
  unless decide (Z = HolType.tyapp (lit "Z") []) do
    throwError "expected a nullary type from the identity predicate"
  let a := HolType.tyvar (lit "A")
  let y := Term.var (lit "y") boolTy
  let fresh := Term.var (lit "x'") boolTy
  let original := Term.var (lit "x") a
  let i := [(boolTy, a)]
  unless decide (vsubst [(x,y)] (.abs x y) = .abs fresh x) do
    throwError "VSUBST captured a free variable"
  unless decide (vsubst [(y,x)] identity = identity) do
    throwError "VSUBST changed a bound variable"
  let .clash w := instCore i (push i [] (lit "x") a) x
    | throwError "INST_CORE did not signal a clash"
  unless decide (w = x ∧ inst i (.abs original x) = .abs fresh x) do
    throwError "INST failed to resolve capture"
  unless decide (inst i (.abs original original) = identity) do
    throwError "INST changed a binder unnecessarily"
  let id' := Term.abs y y
  unless orda [] identity id' == .eq && orda [] (.abs x y) id' != .eq do
    throwError "bound variables were compared incorrectly"
  unless decide (union [identity] [id'] = [identity] ∧ remove id' [identity] = []) do
    throwError "alpha-equivalent hypotheses were mishandled"
  let b := HolType.tyvar (lit "B")
  let polymorphic := Term.var (lit "f") (funTy b (funTy a b))
  unless decide (sortNames (tvars polymorphic) = [lit "A",lit "B"]) do
    throwError "type variables were not sorted or deduplicated"

end Hol2Lean.Candle.Example
