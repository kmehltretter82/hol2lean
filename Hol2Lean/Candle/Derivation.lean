import Hol2Lean.Candle.Instantiation

namespace Hol2Lean.Candle.Standard

private def insert (x : MLString) (xs : List MLString) :=
  if x ∈ xs then xs else x :: xs

def namesUnion (xs ys : List MLString) := xs.foldr insert ys

mutual
  def tyvars : HolType → List MLString
    | .tyvar x => [x]
    | .tyapp _ args => tyvarsList args

  def tyvarsList : List HolType → List MLString
    | [] => []
    | t :: ts => namesUnion (tyvars t) (tyvarsList ts)
end

def tvars : Term → List MLString
  | .var _ a | .const _ a => tyvars a
  | .comb x y | .abs x y => namesUnion (tvars x) (tvars y)

private theorem distinctUnion (ys : List MLString) (h : ys.Nodup) :
    ∀ xs, (namesUnion xs ys).Nodup
  | [] => h
  | x :: xs =>
    let tail := distinctUnion ys h xs
    if he : x ∈ namesUnion xs ys then
      let e : namesUnion (x::xs) ys = namesUnion xs ys := ite_eq_left he
      e.symm ▸ tail
    else
      let e : namesUnion (x::xs) ys = x :: namesUnion xs ys := ite_eq_right he
      e.symm ▸ List.nodup_cons.mpr ⟨he,tail⟩

private theorem distinctTypes : ∀ xs, (tyvarsList xs).Nodup
  | [] => .nil
  | _::xs => distinctUnion _ (distinctTypes xs) _

private theorem distinctType : ∀ a, (tyvars a).Nodup
  | .tyvar _ => List.nodup_cons.mpr ⟨(fun h => nomatch h),.nil⟩
  | .tyapp _ args => distinctTypes args

theorem distinct : ∀ t, (tvars t).Nodup
  | .var _ a | .const _ a => distinctType a
  | .comb _ t | .abs _ t => distinctUnion _ (distinct t) _

private def less (x y : MLString) := compareName x y == .lt

-- INORDER_INSERT and STRING_SORT from holSyntaxLib. Equal names are
-- omitted from both filters, so the length lemma needs distinctness.
private def inOrder (x : MLString) (xs : List MLString) :=
  xs.filter (fun y => less y x) ++ x :: xs.filter (less x)

def sortNames (xs : List MLString) := xs.foldr inOrder []

private theorem octets : ∀ xs : List UInt8, (xs.map UInt8.toNat).map UInt8.ofNat = xs
  | [] => rfl
  | _::xs =>
    let step := congr (congrArg List.cons UInt8.ofNat_toNat) (octets xs)
    step

-- In this toolchain the inferred laws for Nat comparison use classical
-- decidability. Supply the constructive Nat lemmas to the list instances.
private theorem compareEq {x y : MLString} (h : compareName x y = .eq) : x = y :=
  letI : Std.LawfulEqOrd Nat :=
    { compare_self := Nat.compare_eq_eq.mpr rfl, eq_of_compare := Nat.compare_eq_eq.mp }
  let raw : x.bytes.map UInt8.toNat = y.bytes.map UInt8.toNat := Std.compare_eq_iff_eq.mp h
  let bytes := (octets x.bytes).symm.trans
    ((congrArg (List.map UInt8.ofNat) raw).trans (octets y.bytes))
  congrArg MLString.implode bytes

private theorem compareRev (x y) : compareName x y = (compareName y x).swap :=
  letI : Std.OrientedOrd Nat := {eq_swap := fun {a b} => (Nat.compare_swap b a).symm}
  letI : Std.OrientedOrd (List Nat) := List.instOrientedOrd
  Std.OrientedOrd.eq_swap

private theorem skip {p : MLString → Bool} {x} (xs : List MLString) (h : p x = false) :
    ((x::xs).filter p).length = (xs.filter p).length :=
  congrArg List.length (List.filter_cons_of_neg (fun e => Bool.false_ne_true (h.symm.trans e)))

private theorem partitionLength (x : MLString) : ∀ ys : List MLString, x ∉ ys →
    (ys.filter (fun y => less y x)).length + (ys.filter (less x)).length = ys.length
  | [], _ => rfl
  | y::ys, h =>
    let tail := partitionLength x ys (fun m => h (List.mem_cons_of_mem _ m))
    let l := fun y => less y x
    let r := less x
    match c : compareName y x with
    | .eq => False.elim (h (List.mem_cons.mpr (.inl (compareEq c).symm)))
    | .lt =>
      let d : compareName x y = .gt := (compareRev _ _).trans (congrArg Ordering.swap c)
      let hl : l y = true := congrArg (fun z => z == Ordering.lt) c
      let hr : r y = false := congrArg (fun z => z == Ordering.lt) d
      let ll := congrArg List.length (List.filter_cons_of_pos (l := ys) hl)
      let lr := skip ys hr
      let both := congr (congrArg Nat.add ll) lr
      both.trans ((Nat.succ_add _ _).trans (congrArg Nat.succ tail))
    | .gt =>
      let d : compareName x y = .lt := (compareRev _ _).trans (congrArg Ordering.swap c)
      let hl : l y = false := congrArg (fun z => z == Ordering.lt) c
      let hr : r y = true := congrArg (fun z => z == Ordering.lt) d
      let ll := skip ys hl
      let lr := congrArg List.length (List.filter_cons_of_pos (l := ys) hr)
      let both := congr (congrArg Nat.add ll) lr
      both.trans (congrArg Nat.succ tail)

private theorem sortSubset : ∀ xs y, y ∈ sortNames xs → y ∈ xs
  | [], _, h => h
  | _::xs, y, h =>
    let tail := fun m => List.mem_cons_of_mem (a := y) _ (sortSubset xs y m)
    (List.mem_append.mp h).elim
      (fun l => tail (List.mem_filter.mp l).1)
      (fun r => (List.mem_cons.mp r).elim (fun e => List.mem_cons.mpr (.inl e))
        (fun m => tail (List.mem_filter.mp m).1))

theorem sortLength : ∀ {xs : List MLString}, xs.Nodup → (sortNames xs).length = xs.length
  | [], _ => rfl
  | x :: xs, nd =>
    let h := List.nodup_cons.mp nd
    let len := partitionLength x (sortNames xs) (fun m => h.1 (sortSubset xs x m))
    List.length_append.trans (congrArg Nat.succ (len.trans (sortLength h.2)))

def primitives : SyntaxOps :=
  ⟨freeIn, Raconv [], union, remove, image, vsubst, inst, tvars, sortNames⟩

private theorem domains {a b c d} (h : funTy a b = funTy c d) : a = c ∧ b = d :=
  let args := List.cons.inj (HolType.tyapp.inj h).2
  ⟨args.1, (List.cons.inj args.2).1⟩

theorem operands {sig x y} (h : Typed sig (equation x y) boolTy) :
    Typed sig x (typeof x) ∧ Typed sig y (typeof x) :=
  h.parts.elim fun _ first => first.1.parts.elim fun _ second =>
    let e := domains second.1.type
    ⟨e.1.symm ▸ second.2,(domains e.2).1.symm ▸ first.2⟩

private theorem mkComb {sig l₁ l₂ r₁ r₂} (std : StdSig sig)
    (hf : Typed sig (equation l₁ r₁) boolTy) (hx : Typed sig (equation l₂ r₂) boolTy)
    (wt : welltyped (.comb l₁ l₂)) :
    Typed sig (equation (.comb l₁ l₂) (.comb r₁ r₂)) boolTy :=
  let f := operands hf
  let x := operands hx
  let ok := TermOk.comb f.1.1 x.1.1 wt
  wt.elim fun b ht =>
    let l : Typed sig (.comb l₁ l₂) b := ⟨ok,ht⟩
    l.parts.elim fun a hl =>
      let rf : Typed sig r₁ (funTy a b) := hl.1.type ▸ f.2
      let rx : Typed sig r₂ a := hl.2.type ▸ x.2
      Typed.equation std l (rf.comb rx)

def Formula (sig : Signature) (p : Term) := Typed sig p boolTy

def WellFormed (j : Theory × List Term) (c : Term) :=
  TheoryOk j.1 ∧ Formula j.1.1 c ∧ Every (Formula j.1.1) j.2

private theorem empty (sig) : Every (Formula sig) [] := fun _ h => nomatch h

private theorem typed {sig : Signature} {t} (std : StdSig sig) (ok : TermOk sig t) :
    Typed sig t (typeof t) := ⟨ok,(ok.inspect std).1⟩

private theorem eqMp {sig p q p'} (h : Formula sig (equation p q)) (hp : Formula sig p')
    (alpha : Raconv [] p p') : Formula sig q :=
  let ty := (alpha.types (fun _ m => nomatch m)).trans (Typed.type hp)
  Eq.mp (congrArg (Typed sig q) ty) (operands h).2

/-- A derivation in the standard syntax has a well-formed theory and
    well-formed Boolean hypotheses and conclusion. This is the part of
    holSyntaxExtra.proves_term_ok needed by both definitional updates. -/
theorem provesTyped : ∀ {j c}, Proves primitives j c → WellFormed j c
  | _, _, @Proves.abs _ x _ _ _ _ _ _ ha h =>
    let ih := provesTyped h
    let eq := operands ih.2.1
    ⟨ih.1, Typed.equation ih.1.2.2 (eq.1.abs x ha) (eq.2.abs x ha), ih.2.2⟩
  | _, _, .assume ok ht hp =>
    ⟨ok,⟨hp,ht⟩,(empty _).cons ⟨hp,ht⟩⟩
  | _, _, @Proves.beta _ _ x _ _ ok ha ht =>
    let body := typed ok.2.2 ht
    let app := (body.abs x ha).comb (x := .var x _) ⟨.var ha,.var⟩
    ⟨ok,Typed.equation ok.2.2 app body,empty _⟩
  | _, _, @Proves.deductAntisym _ _ _ _ c d hc hd =>
    let l := provesTyped hc
    let r := provesTyped hd
    ⟨l.1,Typed.equation l.1.2.2 l.2.1 r.2.1,
     unionEvery (removeEvery d l.2.2) (removeEvery c r.2.2)⟩
  | _, _, .eqMp he hp ha =>
    let e := provesTyped he
    let p := provesTyped hp
    ⟨e.1,eqMp e.2.1 p.2.1 ha, unionEvery e.2.2 p.2.2⟩
  | _, _, @Proves.inst _ thy _ _ i good h =>
    let ih := provesTyped h
    let step : ∀ t, Formula thy.1 t → Formula thy.1 (vsubst i t) :=
      fun _ ok => substTyped ok.2 ok.1 good
    ⟨ih.1,step _ ih.2.1,imageEvery (f := vsubst i) step ih.2.2⟩
  | _, _, @Proves.instType _ thy _ _ i good h =>
    let ih := provesTyped h
    let step : ∀ t, Formula thy.1 t → Formula thy.1 (inst i t) :=
      fun _ ok => instTyped good ok
    ⟨ih.1,step _ ih.2.1,imageEvery (f := inst i) step ih.2.2⟩
  | _, _, .mkComb hf hx wt =>
    let f := provesTyped hf
    let x := provesTyped hx
    ⟨f.1, mkComb f.1.2.2 f.2.1 x.2.1 wt, unionEvery f.2.2 x.2.2⟩
  | _, _, .refl ok ht =>
    let t := typed ok.2.2 ht
    ⟨ok,Typed.equation ok.2.2 t t,empty _⟩
  | _, _, .axioms ok h => ⟨ok,ok.2.1 _ h,empty _⟩

end Hol2Lean.Candle.Standard
