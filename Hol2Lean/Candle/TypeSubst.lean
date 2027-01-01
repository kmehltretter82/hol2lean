import Hol2Lean.Candle.Substitution

namespace Hol2Lean.Candle.Standard

abbrev TySub := List (HolType × HolType)

def GoodTypes (tys : TySig) (i : TySub) : Prop :=
  ∀ a ∈ i.map Prod.fst, TypeOk tys a

private theorem varOk {tys : TySig} (n : MLString) :
    ∀ {i}, GoodTypes tys i → TypeOk tys (substVar n i)
  | [], _ => .var
  | (_, .tyapp ..) :: i, h => varOk n (i := i) (fun a m => h a (List.mem_cons_of_mem _ m))
  | (a, .tyvar y) :: i, h =>
    if he : n = y then
      let e : substVar n ((a,.tyvar y)::i) = a := ite_eq_left he
      e.symm ▸ h a List.mem_cons_self
    else
      let e : substVar n ((a,.tyvar y)::i) = substVar n i := ite_eq_right he
      e.symm ▸ varOk n (i := i) (fun b m => h b (List.mem_cons_of_mem _ m))

theorem typeSubstListMap (i : TySub) :
    ∀ xs, typeSubstList i xs = xs.map (typeSubst i)
  | [] => rfl
  | x :: xs => congrArg (List.cons (typeSubst i x)) (typeSubstListMap i xs)

theorem typeSubstOk {tys i} (h : GoodTypes tys i) :
    ∀ {a}, TypeOk tys a → TypeOk tys (typeSubst i a)
  | .tyvar n, .var => varOk n h
  | .tyapp n xs, .app arity args =>
    let ty : TypeOk tys (.tyapp n (xs.map (typeSubst i))) :=
      .app ((List.length_map (typeSubst i)).symm ▸ arity) fun _ hx =>
        (List.mem_map.mp hx).elim fun a ha =>
          ha.2 ▸ typeSubstOk h (args a ha.1)
    let e : typeSubst i (.tyapp n xs) = .tyapp n (xs.map (typeSubst i)) :=
      congrArg (HolType.tyapp n) (typeSubstListMap i xs)
    e.symm ▸ ty

def composeTypes (i j : TySub) : TySub :=
  j.map (fun p => (typeSubst i p.1, p.2)) ++ i

private theorem composeVar (i : TySub) (n : MLString) :
    ∀ j, typeSubst i (substVar n j) = substVar n (composeTypes i j)
  | [] => rfl
  | (_, .tyapp ..)::j => composeVar i n j
  | (a, .tyvar y)::j =>
    if h : n = y then
      let l : substVar n ((a,.tyvar y)::j) = a := ite_eq_left h
      let r : substVar n (composeTypes i ((a,.tyvar y)::j)) = typeSubst i a := ite_eq_left h
      (congrArg (typeSubst i) l).trans r.symm
    else
      let l : substVar n ((a,.tyvar y)::j) = substVar n j := ite_eq_right h
      let r : substVar n (composeTypes i ((a,.tyvar y)::j)) =
          substVar n (composeTypes i j) := ite_eq_right h
      (congrArg (typeSubst i) l).trans ((composeVar i n j).trans r.symm)

mutual
  /-- Substitution preserves a declared constant's instance relation. -/
  theorem typeSubstCompose (i j : TySub) :
      ∀ a, typeSubst i (typeSubst j a) = typeSubst (composeTypes i j) a
    | .tyvar n => composeVar i n j
    | .tyapp n xs => congrArg (HolType.tyapp n) (typeSubstComposeList i j xs)

  theorem typeSubstComposeList (i j : TySub) :
      ∀ xs, typeSubstList i (typeSubstList j xs) = typeSubstList (composeTypes i j) xs
    | [] => rfl
    | x :: xs =>
      let eq := congr (congrArg List.cons (typeSubstCompose i j x)) (typeSubstComposeList i j xs)
      eq
end

mutual
  theorem typeSubstNil : ∀ a, typeSubst [] a = a
    | .tyvar _ => rfl
    | .tyapp n xs => congrArg (HolType.tyapp n) (typeSubstNilList xs)

  theorem typeSubstNilList : ∀ xs, typeSubstList [] xs = xs
    | [] => rfl
    | x :: xs =>
      let eq := congr (congrArg List.cons (typeSubstNil x)) (typeSubstNilList xs)
      eq
end

theorem constSubst {sig i n a} (h : GoodTypes sig.1 i)
    (ok : TermOk sig (.const n a)) : Typed sig (.const n (typeSubst i a)) (typeSubst i a) :=
  match ok with
  | .const binding ty ⟨j,eq⟩ =>
    ⟨.const binding (typeSubstOk h ty)
      ⟨composeTypes i j,(congrArg (typeSubst i) eq).trans (typeSubstCompose i j _)⟩, .const⟩

end Hol2Lean.Candle.Standard
