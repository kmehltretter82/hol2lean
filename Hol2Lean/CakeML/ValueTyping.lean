import Hol2Lean.CakeML.Values

/- A least relation for CakeML's fourteen value rules. The two closure
   rules consult the static judgments. All recursive premises, including
   those inside lists and both directions of nsAll2, use the relation R. -/
namespace Hol2Lean.CakeML
open Candle (MLString)
open Candle.Faithful Store

abbrev Related (E : Type) := ValueTyping (Value E)

def typeEnv (R : Related E) (c : Ctors) (s : StoreTypes) (e : SemEnv (Value E)) (Γ : TypeEnv) :=
  nsAll2 (typeCtor c) e.c Γ.c ∧ nsAll2 (fun _ v p => R p.1 c s v p.2) e.v Γ.v

noncomputable def specialize (names : List MLString) (args : List Ty) (fields : List Ty) :=
  fields.map (substType (fupdateList fempty (names.zip args).reverse))

inductive Rule (S : Static) (R : Related S.Expr) :
    Nat → Ctors → StoreTypes → Value S.Expr → Ty → Prop where
  | int : Rule S R n c s (.lit (.int x)) Tint
  | char : Rule S R n c s (.lit (.char x)) Tchar
  | str : Rule S R n c s (.lit (.str x)) Tstring
  | word8 : Rule S R n c s (.lit (.word8 x)) Tword8
  | word64 : Rule S R n c s (.lit (.word64 x)) Tword64
  | float64 : Rule S R n c s (.lit (.float64 x)) Tdouble
  | con {vs names args fields tag i} :
      (∀ a ∈ args, checkFree n [] a) ∧ List.length names = List.length args ∧
      listRel (R n c s) vs (specialize names args fields) ∧
      flookup c tag = some (names,fields,i) →
      Rule S R n c s (.con (some tag) vs) (.app args i)
  | tuple : listRel (R n c s) vs ts → Rule S R n c s (.con none vs) (Ttup ts)
  | closure {e Γ Δ x body a b} :
      okEnv Γ ∧ okContext Δ ∧ numTvs Δ = 0 ∧
      nsAll2 (typeCtor c) (SemEnv.c e) Γ.c ∧
      nsAll2 (fun _ v p => R p.1 c s v p.2) e.v (addContext Δ Γ.v) ∧
      checkFree n [] a ∧ S.typeE Γ (.name x 0 a (bindTvar n Δ)) body b →
      Rule S R n c s (.closure e x body) (Tfn a b)
  | recclosure {e fs x t Γ Δ bs} :
      okEnv Γ ∧ okContext Δ ∧ numTvs Δ = 0 ∧
      nsAll2 (typeCtor c) (SemEnv.c e) Γ.c ∧
      nsAll2 (fun _ v p => R p.1 c s v p.2) e.v (addContext Δ Γ.v) ∧
      S.typeFuns Γ (bindVars 0 bs (bindTvar n Δ)) fs bs ∧ Lib.lookup bs x = some t ∧
      (fs.map Prod.fst).Nodup ∧ x ∈ fs.map Prod.fst →
      Rule S R n c s (.recclosure e fs x) t
  | ref : checkFree 0 [] t ∧ flookup s k = some (.ref t) → Rule S R n c s (.loc True k) (Tref t)
  | bytes : flookup s k = some .bytes → Rule S R n c s (.loc True k) Tword8array
  | array : checkFree 0 [] t ∧ flookup s k = some (.array t) → Rule S R n c s (.loc True k) (Tarray t)
  | vector : checkFree 0 [] t ∧ (∀ v ∈ vs, R n c s v t) → Rule S R n c s (.vector vs) (Tvector t)

theorem freeMore {n m : Nat} (nm : n = 0 ∨ n = m) : ∀ t, checkFree n [] t → checkFree m [] t :=
  tyInduct (P := fun t => checkFree n [] t → checkFree m [] t)
    (fun x => by simp [checkFree])
    (fun i => by rcases nm with rfl | rfl <;> simp [checkFree])
    (fun ts ih i => by simp only [checkFree]; exact fun h t ht => ih t ht (h t ht))

theorem listMono {P Q : A → B → Prop} (f : ∀ x y, P x y → Q x y) :
    ∀ {xs ys}, listRel P xs ys → listRel Q xs ys
  | [], [], _ => True.intro
  | _::_, _::_, h => ⟨f _ _ h.1, listMono f h.2⟩
  | [], _::_, h | _::_, [], h => False.elim h

variable {S : Static} {R Q : Related S.Expr} {c d : Ctors} {s f : StoreTypes}
  {n m : Nat} {v : Value S.Expr} {t : Ty}

theorem ctorMono (cd : weakCT d c) {i : I} {p q} (h : typeCtor c i p q) : typeCtor d i p q :=
  ⟨cd _ _ h.1, h.2⟩

def Grow (S : Static) (n m : Nat) : Prop := n = m ∨ n = 0 ∧ Expansion S

theorem Grow.free (nm : Grow S n m) : ∀ t, checkFree n [] t → checkFree m [] t :=
  freeMore (nm.elim Or.inr fun h => .inl h.1)

private theorem expandE (nm : Grow S n m) {Γ Δ x a exp b}
    (hΓ : okEnv Γ) (hΔ : okContext Δ) (z : numTvs Δ = 0)
    (h : S.typeE Γ (.name x 0 a (bindTvar n Δ)) exp b) :
    S.typeE Γ (.name x 0 a (bindTvar m Δ)) exp b :=
  nm.elim (fun eq => eq ▸ h) fun ⟨eq,laws⟩ =>
    laws.expandE Γ Δ x a exp b m hΓ hΔ z (by simpa [eq, bindTvar] using h)

private theorem expandFuns (nm : Grow S n m) {Γ Δ bs fs}
    (hΓ : okEnv Γ) (hΔ : okContext Δ) (z : numTvs Δ = 0)
    (h : S.typeFuns Γ (bindVars 0 bs (bindTvar n Δ)) fs bs) :
    S.typeFuns Γ (bindVars 0 bs (bindTvar m Δ)) fs bs :=
  nm.elim (fun eq => eq ▸ h) fun ⟨eq,laws⟩ =>
    laws.expandFuns Γ Δ bs fs m hΓ hΔ z (by simpa [eq, bindTvar] using h)

/-- Immediate subvalues use the current binder count. Captured variables
    keep the counts from their own environment entries. -/
theorem Rule.lift (nm : Grow S n m) (cd : weakCT d c) (sf : weakS f s)
    (sub : ∀ v t, R n c s v t → Q m d f v t)
    (captured : ∀ i v t, R i c s v t → Q i d f v t)
    (step : Rule S R n c s v t) : Rule S Q m d f v t :=
  match step with
  | .int => .int
  | .char => .char
  | .str => .str
  | .word8 => .word8
  | .word64 => .word64
  | .float64 => .float64
  | .con ⟨free,len,vs,entry⟩ =>
    .con ⟨fun a ha => nm.free a (free a ha),len,listMono sub vs,cd _ _ entry⟩
  | .tuple ts => .tuple (listMono sub ts)
  | .closure ⟨a,b,z,ctors,vars,free,body⟩ =>
    .closure ⟨a,b,z,nsAll2Mono ctors (fun _ _ _ h => ctorMono cd h),
      nsAll2Mono vars (fun _ _ _ => captured _ _ _),nm.free _ free,expandE nm a b z body⟩
  | .recclosure ⟨a,b,z,ctors,vars,fs,rest⟩ =>
    .recclosure ⟨a,b,z,nsAll2Mono ctors (fun _ _ _ h => ctorMono cd h),
      nsAll2Mono vars (fun _ _ _ => captured _ _ _),expandFuns nm a b z fs,rest⟩
  | .ref h => .ref ⟨h.1,sf _ _ h.2⟩
  | .bytes h => .bytes (sf _ _ h)
  | .array h => .array ⟨h.1,sf _ _ h.2⟩
  | .vector h => .vector ⟨h.1,fun v hv => sub _ _ (h.2 v hv)⟩

def Closed (S : Static) (R : Related S.Expr) :=
  ∀ ⦃n c s v t⦄, Rule S R n c s v t → R n c s v t

def typeV (S : Static) : Related S.Expr :=
  fun n c s v t => ∀ R, Closed S R → R n c s v t

theorem Rule.mono (h : ∀ i c s v t, R i c s v t → Q i c s v t) :
    Rule S R n c s v t → Rule S Q n c s v t :=
  Rule.lift (.inl rfl) (fun _ _ => id) (fun _ _ => id) (h n c s) (fun i => h i c s)

theorem roll (step : Rule S (typeV S) n c s v t) : typeV S n c s v t :=
  fun P close => close (step.mono fun _ _ _ _ _ h => h P close)

theorem unroll (h : typeV S n c s v t) : Rule S (typeV S) n c s v t :=
  h _ fun _ _ _ _ _ step => step.mono (fun _ _ _ _ _ => roll)

theorem weakenValue (h : typeV S n c s v t) (nm : Grow S n m) (cd : weakCT d c) (sf : weakS f s) :
    typeV S m d f v t :=
  h (fun n c s v t => ∀ m d f, Grow S n m → weakCT d c → weakS f s → typeV S m d f v t)
    (fun _ _ _ _ _ step m d f nm cd sf =>
      roll (step.lift nm cd sf
        (fun _ _ sub => sub m d f nm cd sf)
        (fun i _ _ sub => sub i d f (.inl rfl) cd sf))) m d f nm cd sf

theorem typeVStable (S : Static) : Stable (typeV S) :=
  fun _ _ _ _ _ h _ _ => weakenValue h (.inl rfl)

theorem refIff {k : Nat} : typeV S n c s (.loc True k) (Tref t) ↔
    checkFree 0 [] t ∧ flookup s k = some (.ref t) := by
  refine ⟨fun h => ?_,fun h => roll (.ref h)⟩
  cases unroll h <;> assumption

end Hol2Lean.CakeML
