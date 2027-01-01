import Hol2Lean.Candle.Theory

/- The order and alpha equivalence from Candle's holSyntax. The
   hypothesis operations compare bound variables in their context. -/
namespace Hol2Lean.Candle

-- Types contain a nested list of types. Decide both equalities by
-- simultaneous recursion to avoid a classical fallback.
mutual
  def decType : (x y : HolType) → Decidable (x = y)
    | .tyvar x, .tyvar y =>
      if h : x = y then isTrue (congrArg _ h) else isFalse fun e => h (HolType.tyvar.inj e)
    | .tyvar _, .tyapp .. | .tyapp .., .tyvar _ => isFalse fun e => nomatch e
    | .tyapp x xs, .tyapp y ys =>
      if h : x = y then
        match decTypes xs ys with
        | .isTrue ht => isTrue (congr (congrArg HolType.tyapp h) ht)
        | .isFalse ht => isFalse fun e => ht (HolType.tyapp.inj e).2
      else isFalse fun e => h (HolType.tyapp.inj e).1

  def decTypes : (xs ys : List HolType) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse fun e => nomatch e
    | x :: xs, y :: ys =>
      match decType x y, decTypes xs ys with
      | .isTrue h, .isTrue ht => isTrue (congr (congrArg List.cons h) ht)
      | .isFalse h, _ => isFalse fun e => h (List.cons.inj e).1
      | _, .isFalse ht => isFalse fun e => ht (List.cons.inj e).2
end

instance : DecidableEq HolType := decType
deriving instance DecidableEq for Term

namespace Standard

def compareName (x y : MLString) : Ordering :=
  compare (x.bytes.map UInt8.toNat) (y.bytes.map UInt8.toNat)

private def next : Ordering → Ordering → Ordering
  | .eq, c => c
  | c, _ => c

mutual
  def compareType : HolType → HolType → Ordering
    | .tyvar x, .tyvar y => compareName x y
    | .tyvar _, .tyapp .. => .lt
    | .tyapp .., .tyvar _ => .gt
    | .tyapp x xs, .tyapp y ys => next (compareName x y) (compareTypes xs ys)

  def compareTypes : List HolType → List HolType → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys => next (compareType x y) (compareTypes xs ys)
end

abbrev Bindings := List (Term × Term)

def alphaVars : Bindings → Term → Term → Prop
  | [], s, t => s = t
  | (x,y) :: env, s, t => (s,t) = (x,y) ∨ (x ≠ s ∧ y ≠ t ∧ alphaVars env s t)

inductive Raconv : Bindings → Term → Term → Prop where
  | var {e x a y b} : alphaVars e (.var x a) (.var y b) →
      Raconv e (.var x a) (.var y b)
  | const {e x a} : Raconv e (.const x a) (.const x a)
  | comb {e f x g y} : Raconv e f g → Raconv e x y → Raconv e (.comb f x) (.comb g y)
  | abs {e v w s t} : typeof v = typeof w → Raconv ((v,w)::e) s t →
      Raconv e (.abs v s) (.abs w t)

private def sameTypes (e : Bindings) : Prop := ∀ p ∈ e, typeof p.1 = typeof p.2

private theorem alphaTypes (s t : Term) :
    ∀ {e}, alphaVars e s t → sameTypes e → typeof s = typeof t
  | [], h, _ => congrArg typeof h
  | _::_, h, hs => h.elim
      (fun he => hs (s,t) (he.symm ▸ List.mem_cons_self))
      (fun h => alphaTypes s t h.2.2 (fun p hp => hs p (List.mem_cons_of_mem _ hp)))

theorem Raconv.types : ∀ {e s t}, Raconv e s t → sameTypes e → typeof s = typeof t
  | _, _, _, .var h, hs => alphaTypes _ _ h hs
  | _, _, _, .const, _ => rfl
  | _, _, _, .comb hf _, hs => congrArg codomain (types hf hs)
  | _, _, _, .abs h ht, hs =>
    let body := types ht fun _ hp =>
      (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ h) (fun hp => hs _ hp)
    let eq := congr (congrArg funTy h) body
    eq

private def compareVar (s t : Term) (c : Ordering) : Bindings → Ordering
  | [] => c
  | (x,y) :: env =>
    if s = x then if t = y then .eq else .lt
    else if t = y then .gt else compareVar s t c env

def orda (env : Bindings) : Term → Term → Ordering
  | .var x a, .var y b => compareVar (.var x a) (.var y b)
      (next (compareName x y) (compareType a b)) env
  | .var .., _ => .lt
  | _, .var .. => .gt
  | .const x a, .const y b => next (compareName x y) (compareType a b)
  | .const .., _ => .lt
  | _, .const .. => .gt
  | .comb f x, .comb g y => next (orda env f g) (orda env x y)
  | .comb .., _ => .lt
  | _, .comb .. => .gt
  | .abs v s, .abs w t =>
    next (compareType (typeof v) (typeof w)) (orda ((v,w)::env) s t)

def Every (P : Term → Prop) (xs : List Term) := ∀ x ∈ xs, P x

theorem Every.head {P x xs} (h : Every P (x::xs)) : P x := h x List.mem_cons_self

theorem Every.tail {P x xs} (h : Every P (x::xs)) : Every P xs :=
  fun _ hx => h _ (List.mem_cons_of_mem _ hx)

theorem Every.cons {P x xs} (h : Every P xs) (hx : P x) : Every P (x::xs) :=
  fun _ hp => (List.mem_cons.mp hp).elim (fun e => e.symm ▸ hx) (h _)

/-- Candle's TERM_UNION, with evidence that every result is drawn from
    its inputs. This does not require sortedness or an order axiom. -/
private def merge (xs ys : List Term) :
    {zs : List Term // ∀ P, Every P xs → Every P ys → Every P zs} :=
  match xs, ys with
  | [], bs => ⟨bs, fun _ _ h => h⟩
  | a::as, [] => ⟨a::as, fun _ h _ => h⟩
  | a::as, b::bs =>
    match orda [] a b with
    | .eq =>
      let t := merge as bs
      ⟨a::t.val, fun P l r => (t.property P l.tail r.tail).cons l.head⟩
    | .lt =>
      let t := merge as (b::bs)
      ⟨a::t.val, fun P l r => (t.property P l.tail r).cons l.head⟩
    | .gt =>
      let t := merge (a::as) bs
      ⟨b::t.val, fun P l r => (t.property P l r.tail).cons r.head⟩
termination_by xs.length + ys.length

def union (xs ys : List Term) := (merge xs ys).val

theorem unionEvery {P xs ys} (l : Every P xs) (r : Every P ys) : Every P (union xs ys) :=
  (merge xs ys).property P l r

private def removeOne (x : Term) (xs : List Term) :
    {ys : List Term // ∀ P, Every P xs → Every P ys} :=
  match xs with
  | [] => ⟨[], fun _ h => h⟩
  | y::ys =>
    match orda [] x y with
    | .gt =>
      let t := removeOne x ys
      ⟨y::t.val, fun P h => (t.property P h.tail).cons h.head⟩
    | .eq => ⟨ys, fun _ h => h.tail⟩
    | .lt => ⟨y::ys, fun _ h => h⟩

def remove (x : Term) (xs : List Term) := (removeOne x xs).val

theorem removeEvery {P xs} (x) (h : Every P xs) : Every P (remove x xs) :=
  (removeOne x xs).property P h

def image (f : Term → Term) : List Term → List Term
  | [] => []
  | x :: xs => union [f x] (image f xs)

theorem imageEvery {P Q : Term → Prop} {f : Term → Term} (ok : ∀ t, P t → Q (f t)) :
    ∀ {xs}, Every P xs → Every Q (image f xs)
  | [], _ => fun _ h => nomatch h
  | x::_, h =>
    let empty : Every Q [] := fun _ h => nomatch h
    unionEvery (empty.cons (ok x h.head)) (imageEvery ok h.tail)

end Standard
end Hol2Lean.Candle
