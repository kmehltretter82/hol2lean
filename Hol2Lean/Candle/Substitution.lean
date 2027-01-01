import Hol2Lean.Candle.Order

namespace Hol2Lean.Candle.Standard

def Typed (sig : Signature) (t : Term) (a : HolType) : Prop :=
  TermOk sig t ∧ HasType t a

theorem Typed.type {sig t a} (h : Typed sig t a) : typeof t = a := (inspectType h.2).1

theorem Typed.comb {sig f x a b} (hf : Typed sig f (funTy a b)) (hx : Typed sig x a) :
    Typed sig (.comb f x) b :=
  let ht := HasType.comb hf.2 hx.2
  ⟨.comb hf.1 hx.1 ⟨_,ht⟩, ht⟩

theorem Typed.parts {sig f x b} (h : Typed sig (.comb f x) b) :
    ∃ a, Typed sig f (funTy a b) ∧ Typed sig x a :=
  match h with
  | ⟨.comb hf hx _, .comb tf tx⟩ => ⟨_, ⟨hf,tf⟩, ⟨hx,tx⟩⟩

theorem Typed.abs {sig t a b} (n : MLString) (ha : TypeOk sig.1 a) (ht : Typed sig t b) :
    Typed sig (.abs (.var n a) t) (funTy a b) := ⟨.abs ha ht.1, .abs ht.2⟩

theorem Typed.equation {sig t u a} (std : StdSig sig) (ht : Typed sig t a) (hu : Typed sig u a) :
    Typed sig (equation t u) boolTy :=
  ⟨equationOk std ht.1 hu.1 (ht.type.trans hu.type.symm),
   .comb (.comb .const (ht.type.symm ▸ ht.2)) (ht.type.symm ▸ hu.2)⟩

def freeIn (v : Term) : Term → Prop
  | .var x a => Term.var x a = v
  | .const x a => Term.const x a = v
  | .comb f x => freeIn v f ∨ freeIn v x
  | .abs w t => w ≠ v ∧ freeIn v t

private def decFree (v : Term) : (t : Term) → Decidable (freeIn v t)
  | .var x a => decEq (Term.var x a) v
  | .const x a => decEq (Term.const x a) v
  | .comb f x =>
    letI := decFree v f
    letI := decFree v x
    inferInstanceAs (Decidable (freeIn v f ∨ freeIn v x))
  | .abs w t =>
    letI := decFree v t
    inferInstanceAs (Decidable (w ≠ v ∧ freeIn v t))

instance (v t : Term) : Decidable (freeIn v t) := decFree v t

private def maxName : Term → Nat
  | .var n _ => n.bytes.length
  | .const .. => 0
  | .comb f x => max (maxName f) (maxName x)
  | .abs _ t => maxName t

private theorem nameBound (n : MLString) (a : HolType) :
    ∀ t, freeIn (.var n a) t → n.bytes.length ≤ maxName t
  | .var _ _, h => (Term.var.inj h).1 ▸ Nat.le_refl _
  | .const .., h => nomatch h
  | .comb f x, h => h.elim
    (fun hf => Nat.le_trans (nameBound n a f hf) (Nat.le_max_left _ _))
    (fun hx => Nat.le_trans (nameBound n a x hx) (Nat.le_max_right _ _))
  | .abs _ t, h => nameBound n a t h.2

private def prime (n : MLString) : MLString := .implode (n.bytes ++ [39])

private def seek (t : Term) (a : HolType) : Nat → MLString → MLString
  | 0, n => n
  | k+1, n => if freeIn (.var n a) t then seek t a k (prime n) else n

private theorem primeLength (n : MLString) (k : Nat) :
    (prime n).bytes.length + k = n.bytes.length + (k+1) := by
  simp [prime, Nat.succ_add, Nat.add_assoc]

def primed (n : MLString) : Nat → MLString
  | 0 => n
  | k+1 => primed (prime n) k

/-- HOL4 specifies VARIANT_PRIMES by the least number of apostrophes
    needed to avoid the free variables of the given type. -/
def FirstFresh (t : Term) (a : HolType) (n m : MLString) : Prop :=
  ¬freeIn (.var m a) t ∧
  ∃ k, m = primed n k ∧ ∀ j, j < k → freeIn (.var (primed n j) a) t

private theorem firstHere {t a n} (f : ¬freeIn (.var n a) t) : FirstFresh t a n n :=
  ⟨f,0,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

private theorem seekFirst (t : Term) (a : HolType) :
    ∀ k (n : MLString), maxName t < n.bytes.length + k → FirstFresh t a n (seek t a k n)
  | 0, n, h => firstHere (fun f => Nat.not_lt_of_ge (nameBound n a t f) h)
  | k+1, n, h =>
    if f : freeIn (.var n a) t then
      let e : seek t a (k+1) n = seek t a k (prime n) := ite_eq_left f
      let ih := seekFirst t a k (prime n) ((primeLength n k).symm ▸ h)
      let step : FirstFresh t a n (seek t a k (prime n)) :=
        ⟨ih.1, ih.2.elim fun l hl => ⟨l+1, hl.1, fun j hj =>
          match j with
          | 0 => f
          | j+1 => hl.2 j (Nat.lt_of_succ_lt_succ hj)⟩⟩
      e.symm ▸ step
    else
      let e : seek t a (k+1) n = n := ite_eq_right f
      Eq.mpr (congrArg (FirstFresh t a n) e) (firstHere f)

/-- VARIANT chooses the first available primed name. A longer name than
    every variable in the term is always available. -/
def variant (t : Term) (n : MLString) (a : HolType) := seek t a (maxName t + 1) n

theorem variantSpec (t : Term) (n : MLString) (a : HolType) :
    FirstFresh t a n (variant t n a) :=
  seekFirst t a _ n (Nat.le_add_left _ _)

theorem variantFresh (t : Term) (n : MLString) (a : HolType) :
    ¬freeIn (.var (variant t n a) a) t := (variantSpec t n a).1

def lookup (v : Term) (d : Term) : Bindings → Term
  | [] => d
  | (x,y) :: i => if y = v then x else lookup v d i

theorem lookupMem (v d : Term) :
    ∀ i, (lookup v d i, v) ∈ i ∨ lookup v d i = d
  | [] => .inr rfl
  | (x,y)::i =>
    if h : y = v then
      let e : lookup v d ((x,y)::i) = x := ite_eq_left h
      .inl (e.symm ▸ h ▸ List.mem_cons_self)
    else
      let e : lookup v d ((x,y)::i) = lookup v d i := ite_eq_right h
      (lookupMem v d i).elim
        (fun m => .inl (e.symm ▸ List.mem_cons_of_mem _ m)) (fun eq => .inr (e.trans eq))

def restrict (v : Term) (i : Bindings) := i.filter fun p => decide (p.2 ≠ v)

def captures (v t : Term) (i : Bindings) :=
  i.any fun p => decide (freeIn v p.1 ∧ freeIn p.2 t)

def destVar : Term → MLString × HolType
  | .var n a => (n,a)
  | _ => default

private def underBinder (v t : Term) (f : Bindings → Term) (i : Bindings) :=
  let u := f i
  if captures v t i then
    let (n,a) := destVar v
    let z := Term.var (variant u n a) a
    Term.abs z (f ((z,v)::i))
  else Term.abs v u

/-- HOL4 VSUBST. Each replacement is paired with the variable it replaces.
    When a binder would capture a free variable we rename it and retry
    the body with the additional substitution at the front. -/
def vsubst (i : Bindings) : Term → Term
  | .var n a => lookup (.var n a) (.var n a) i
  | .const n a => .const n a
  | .comb f x => .comb (vsubst i f) (vsubst i x)
  | .abs v t => underBinder v t (fun j => vsubst j t) (restrict v i)

theorem substAbs (n : MLString) (a : HolType) (t : Term) (i : Bindings) (P : Term → Prop)
    (keep : captures (.var n a) t (restrict (.var n a) i) ≠ true →
      P (.abs (.var n a) (vsubst (restrict (.var n a) i) t)))
    (rename : ∀ m, ¬freeIn (.var m a) (vsubst (restrict (.var n a) i) t) →
      P (.abs (.var m a) (vsubst ((.var m a, .var n a)::restrict (.var n a) i) t))) :
    P (vsubst i (.abs (.var n a) t)) :=
  let v := Term.var n a
  let j := restrict v i
  let u := vsubst j t
  if h : captures v t j then
    let m := variant u n a
    let e : vsubst i (.abs v t) = .abs (.var m a) (vsubst ((.var m a,v)::j) t) := ite_eq_left h
    e.symm ▸ rename m (variantFresh u n a)
  else
    let e : vsubst i (.abs v t) = .abs v u := ite_eq_right h
    e.symm ▸ keep h

/-- Precisely the substitution side condition of the INST inference rule. -/
def Good (sig : Signature) (i : Bindings) : Prop :=
  ∀ s s', (s',s) ∈ i → ∃ x a, s = Term.var x a ∧ HasType s' a ∧ TermOk sig s'

theorem Good.weaken {sig i} (h : Good sig i) (v : Term) : Good sig (restrict v i) :=
  fun _ _ m => h _ _ (List.mem_filter.mp m).1

theorem Good.rename {sig i a} (h : Good sig i) (x y : MLString) (ha : TypeOk sig.1 a) :
    Good sig ((.var y a,.var x a)::i) :=
  fun s u m => (List.mem_cons.mp m).elim
    (fun e =>
      let eq : u = .var y a := congrArg Prod.fst e
      ⟨x,a, congrArg Prod.snd e, eq.symm ▸ HasType.var, eq.symm ▸ TermOk.var ha⟩)
    (h s u)

private theorem substVar {sig i n a} (h : Good sig i) (ok : TermOk sig (.var n a)) :
    Typed sig (vsubst i (.var n a)) a :=
  (lookupMem (.var n a) (.var n a) i).elim (fun m =>
    (h _ _ m).elim fun _ hx => hx.elim fun _ e =>
      ⟨e.2.2, (Term.var.inj e.1).2.symm ▸ e.2.1⟩)
    (fun e =>
      let eq : vsubst i (.var n a) = .var n a := e
      eq.symm ▸ And.intro ok HasType.var)

theorem substTyped {sig : Signature} :
    ∀ {t a i}, HasType t a → TermOk sig t → Good sig i → Typed sig (vsubst i t) a
  | _, _, _, .var, ok, h => substVar h ok
  | _, _, _, .const, ok, _ => ⟨ok,.const⟩
  | _, _, _, .comb tf tx, .comb hf hx _, h =>
    (substTyped tf hf h).comb (substTyped tx hx h)
  | _, _, i, @HasType.abs n a t b ht, .abs ha ok, h =>
    let j := h.weaken (.var n a)
    substAbs n a t i (fun u => Typed sig u (funTy a b))
      (fun _ => (substTyped ht ok j).abs n ha)
      (fun m _ => (substTyped ht ok (j.rename n m ha)).abs m ha)

end Hol2Lean.Candle.Standard
