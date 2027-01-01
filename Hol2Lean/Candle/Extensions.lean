import Hol2Lean.Candle.Derivation

namespace Hol2Lean.Candle

def Fresh (n : MLString) (m : FMap MLString α) :=
  ∀ a, ¬m.val n a

namespace Standard

def Closed (t : Term) := ∀ n a, ¬freeIn (.var n a) t

abbrev Witnesses := List (MLString × Term)

def witnessEq (p : MLString × Term) := equation (.var p.1 (typeof p.2)) p.2

def declarations (ws : Witnesses) := ws.map fun p => (p.1, typeof p.2)

/-- The five rules in holSyntax.updates, including their original
    freshness, closure and variable side conditions. -/
inductive Updates : Update → Context → Prop where
  | newAxiom {c p} : HasType p boolTy → TERM primitives c p → Updates (.newAxiom p) c
  | newConst {c n a} : Fresh n (sigOf primitives c).2 → TYPE primitives c a →
      Updates (.newConst n a) c
  | constSpec {c ws p} :
      Proves primitives (thyOf primitives c,ws.map witnessEq) p →
      (∀ t ∈ ws.map Prod.snd, Closed t ∧ ∀ v ∈ tvars t, v ∈ tyvars (typeof t)) →
      (∀ n a, freeIn (.var n a) p → (n,a) ∈ declarations ws) →
      (∀ n ∈ ws.map Prod.fst, Fresh n (sigOf primitives c).2) →
      (ws.map Prod.fst).Nodup → Updates (.constSpec ws p) c
  | newType {c n k} : Fresh n (sigOf primitives c).1 → Updates (.newType n k) c
  | typeDefn {c n pred abs rep witness} :
      Proves primitives (thyOf primitives c,[]) (.comb pred witness) →
      Closed pred → Fresh n (sigOf primitives c).1 →
      Fresh abs (sigOf primitives c).2 → Fresh rep (sigOf primitives c).2 →
      abs ≠ rep → Updates (.typeDefn n pred abs rep) c

/-- Reflexive transitive closure of prepending a valid update. -/
inductive Extends : Context → Context → Prop where
  | refl (c) : Extends c c
  | cons {c start u} : Updates u c → Extends c start → Extends (u::c) start

private def Includes (m n : FMap MLString α) : Prop :=
  ∀ k a, m.val k a → n.val k a

private theorem includesCons {xs : List (MLString × α)} {n : MLString} {v : α}
    (fresh : Fresh n (alistToFmap xs)) :
    Includes (alistToFmap xs) (alistToFmap ((n,v)::xs)) :=
  fun _ a h => .inr ⟨fun e => fresh a (e ▸ h), h⟩

private theorem liftType {τ υ : TySig} (inc : Includes τ υ) :
    ∀ {a}, TypeOk τ a → TypeOk υ a
  | _, .var => .var
  | _, .app h children => .app (inc _ _ h) fun _ ha => liftType inc (children _ ha)

private theorem liftTerm {sig sig' : Signature} (tys : Includes sig.1 sig'.1)
    (tms : Includes sig.2 sig'.2) : ∀ {t}, TermOk sig t → TermOk sig' t
  | _, .var h => .var (liftType tys h)
  | _, .const n h i => .const (tms _ _ n) (liftType tys h) i
  | _, .comb hf hx h => .comb (liftTerm tys tms hf) (liftTerm tys tms hx) h
  | _, .abs a t => .abs (liftType tys a) (liftTerm tys tms t)

private theorem liftTheory {thy : Theory} (ok : TheoryOk thy) (sig : Signature)
    (tys : Includes thy.1.1 sig.1) (tms : Includes thy.1.2 sig.2)
    (ranges : ∀ n a, sig.2.val n a → TypeOk sig.1 a) :
    TheoryOk (sig,thy.2) :=
  ⟨ranges, fun p hp =>
    let h := ok.2.1 p hp
    ⟨liftTerm tys tms h.1, h.2⟩,
   tys _ _ ok.2.2.1, tys _ _ ok.2.2.2.1, tms _ _ ok.2.2.2.2⟩

private theorem stepType {o c n} (k : Nat) (ok : TheoryOk (thyOf o c))
    (fresh : Fresh n (sigOf o c).1) :
    TheoryOk (thyOf o (.newType n k :: c)) :=
  let inc := includesCons (v := k) fresh
  liftTheory ok (sigOf o (.newType n k :: c)) inc (fun _ _ h => h)
    (fun name a h => liftType inc (ok.1 name a h))

private theorem stepConst {o c n a} (ok : TheoryOk (thyOf o c))
    (fresh : Fresh n (sigOf o c).2) (ha : TypeOk (sigOf o c).1 a) :
    TheoryOk (thyOf o (.newConst n a :: c)) :=
  liftTheory ok (sigOf o (.newConst n a :: c)) (fun _ _ h => h)
    (includesCons (v := a) fresh) fun name ty h =>
      h.elim (fun h => h.2.symm ▸ ha) (fun h => ok.1 name ty h.2)

private theorem stepAxiom {o c p} (ok : TheoryOk (thyOf o c))
    (ht : HasType p boolTy) (hp : TERM o c p) : TheoryOk (thyOf o (.newAxiom p :: c)) :=
  ⟨ok.1, fun t h => (List.mem_cons.mp h).elim
    (fun eq => eq.symm ▸ And.intro hp ht) (ok.2.1 t), ok.2.2⟩


private theorem declared {sig : Signature} {n a} (entry : sig.2.val n a)
    (ok : TypeOk sig.1 a) : Typed sig (.const n a) a :=
  ⟨.const entry ok ⟨[], (typeSubstNil a).symm⟩, .const⟩

private theorem absTypeOk (c n pred) :
    TYPE primitives (.newType n (tvars pred).length :: c) (absType primitives n pred) :=
  let names := sortNames (tvars pred)
  let len : (names.map HolType.tyvar).length = (tvars pred).length :=
    (List.length_map _).trans (sortLength (distinct pred))
  .app (.inl ⟨rfl,len⟩) fun _ hx =>
    (List.mem_map.mp hx).elim fun _ ha => ha.2 ▸ TypeOk.var

/-- Build both constants and the two equations of a type definition.
    Each new equation is a well-typed Boolean in the enlarged signature. -/
private theorem stepDefn {c n pred abs rep witness}
    (ok : TheoryOk (thyOf primitives c))
    (p : Proves primitives (thyOf primitives c,[]) (.comb pred witness))
    (hn : Fresh n (sigOf primitives c).1)
    (ha : Fresh abs (sigOf primitives c).2)
    (hr : Fresh rep (sigOf primitives c).2) (ne : abs ≠ rep) :
    TheoryOk (thyOf primitives (.typeDefn n pred abs rep :: c)) :=
  let parts := Typed.parts (provesTyped p).2.1
  parts.elim fun d h =>
    let k := (tvars pred).length
    let A := absType primitives n pred
    let R := domain (typeof pred)
    let e : R = d := congrArg domain h.1.type
    let c₁ := Update.newType n k :: c
    let ok₁ := stepType k ok hn
    let inc := includesCons (v := k) hn
    let okAbs := absTypeOk c n pred
    let okRep : TYPE primitives c₁ R :=
      let ty := h.2.type ▸ (h.2.1.inspect ok.2.2).2
      e.symm ▸ liftType inc ty
    let rty := TypeOk.arr ok₁.2.2.1 okAbs okRep
    let aty := TypeOk.arr ok₁.2.2.1 okRep okAbs
    let c₂ := Update.newConst rep (funTy A R) :: c₁
    let ok₂ := stepConst ok₁ hr rty
    let ha' : Fresh abs (sigOf primitives c₂).2 :=
      fun ty b => b.elim (fun h => ne h.1) (fun h => ha ty h.2)
    let ok₃ := stepConst ok₂ ha' aty
    let c₃ := Update.newConst abs (funTy R A) :: c₂
    let sig := sigOf primitives c₃
    let std := ok₃.2.2
    let repConst := declared (sig := sig) (n := rep) (.inr ⟨Ne.symm ne,.inl ⟨rfl,rfl⟩⟩) rty
    let absConst := declared (sig := sig) (n := abs) (.inl ⟨rfl,rfl⟩) aty
    let a : Typed sig (.var (lit "a") A) A := ⟨.var okAbs,.var⟩
    let r : Typed sig (.var (lit "r") R) R := ⟨.var okRep,.var⟩
    let eq₁ := Typed.equation std (absConst.comb (repConst.comb a)) a
    let eq₂ := Typed.equation std (repConst.comb (absConst.comb r)) r
    let predOk : Typed sig pred (funTy R boolTy) :=
      let keep : Includes (sigOf primitives c).2 sig.2 :=
        fun _ ty entry => .inr ⟨fun h => ha ty (h ▸ entry),
          .inr ⟨fun h => hr ty (h ▸ entry),entry⟩⟩
      ⟨liftTerm inc keep h.1.1, e.symm ▸ h.1.2⟩
    let eq₃ := Typed.equation std (predOk.comb r) eq₂
    stepAxiom (stepAxiom ok₃ eq₃.2 eq₃.1) eq₁.2 eq₁.1

private def extendConstants (xs : List (MLString × HolType)) (ws : Witnesses) :=
  alistToFmap (declarations ws ++ xs)

private theorem keepsConstants (xs) :
    ∀ {ws}, (∀ n ∈ ws.map Prod.fst, Fresh n (alistToFmap xs)) →
      Includes (alistToFmap xs) (extendConstants xs ws)
  | [], _ => fun _ _ h => h
  | (_,_)::ws, fresh => fun _ ty h =>
    .inr ⟨fun e => fresh _ List.mem_cons_self ty (e ▸ h),
      keepsConstants xs (ws := ws)
        (fun n m => fresh n (List.mem_cons_of_mem _ m)) _ ty h⟩

private theorem newBinding (xs) :
    ∀ {ws : Witnesses}, (ws.map Prod.fst).Nodup → ∀ p ∈ ws,
      (extendConstants xs ws).val p.1 (typeof p.2)
  | [], _, _, m => nomatch m
  | _ :: _, h, q, m =>
    let nd := List.nodup_cons.mp h
    (List.mem_cons.mp m).elim (fun e => e.symm ▸ Or.inl ⟨rfl,rfl⟩)
      fun hm => .inr ⟨fun e => nd.1 (List.mem_map.mpr ⟨q,hm,e⟩),
        newBinding xs nd.2 q hm⟩

private theorem bindingTypes {tys : TySig} {xs : List (MLString × HolType)}
    (range : ∀ n a, (alistToFmap xs).val n a → TypeOk tys a) :
    ∀ {ws}, (∀ p ∈ ws, TypeOk tys (typeof p.2)) →
      ∀ n a, (extendConstants xs ws).val n a → TypeOk tys a
  | [], _ => range
  | p::ws, h => fun n a m =>
    m.elim (fun head => head.2.symm ▸ h p List.mem_cons_self)
      (fun tail => bindingTypes range (ws := ws) (fun q hq => h q (List.mem_cons_of_mem p hq))
        n a tail.2)

private def replacement (p : MLString × Term) :=
  (Term.const p.1 (typeof p.2), Term.var p.1 (typeof p.2))

private theorem replacementsOk {sig : Signature} {ws : Witnesses}
    (entry : ∀ p ∈ ws, sig.2.val p.1 (typeof p.2))
    (ok : ∀ p ∈ ws, TypeOk sig.1 (typeof p.2)) : Good sig (ws.map replacement) :=
  fun _ u m => (List.mem_map.mp m).elim fun p h =>
    let ht := declared (entry p h.1) (ok p h.1)
    let eq : Term.const p.1 (typeof p.2) = u := congrArg Prod.fst h.2
    ⟨p.1, typeof p.2, (congrArg Prod.snd h.2).symm, eq ▸ ht.2, eq ▸ ht.1⟩

/-- Each witness type is obtained from the corresponding proved
    hypothesis. Substitute the newly declared constants for the variables
    of the proved proposition in the extended signature. -/
private theorem stepSpec {c ws p} (ok : TheoryOk (thyOf primitives c))
    (proof : Proves primitives (thyOf primitives c,ws.map witnessEq) p)
    (fresh : ∀ n ∈ ws.map Prod.fst, Fresh n (sigOf primitives c).2)
    (distinct : (ws.map Prod.fst).Nodup) :
    TheoryOk (thyOf primitives (.constSpec ws p :: c)) :=
  let wf := provesTyped proof
  let types : ∀ q ∈ ws, TYPE primitives c (typeof q.2) :=
    fun q h =>
      let eq := wf.2.2 _ (List.mem_map.mpr ⟨q,h,rfl⟩)
      let var := (operands eq).1
      (var.1.inspect ok.2.2).2
  let sig := sigOf primitives (.constSpec ws p :: c)
  let inc := keepsConstants (constList primitives c) (ws := ws) fresh
  let ranges := bindingTypes (xs := constList primitives c) ok.1 (ws := ws) types
  let enlarged := liftTheory ok sig (fun _ _ h => h) inc ranges
  let hp := liftTerm (sig := sigOf primitives c) (sig' := sig) (fun _ _ h => h) inc wf.2.1.1
  let good := replacementsOk (sig := sig) (newBinding _ distinct) types
  let ax := substTyped wf.2.1.2 hp good
  ⟨enlarged.1, fun t m =>
    (List.mem_cons.mp m).elim (fun e => e.symm ▸ ax) (enlarged.2.1 t), enlarged.2.2⟩

theorem updatesTheoryOk {c u} (ok : TheoryOk (thyOf primitives c)) :
    Updates u c → TheoryOk (thyOf primitives (u::c))
  | .newType fresh => stepType _ ok fresh
  | .newConst fresh h => stepConst ok fresh h
  | .newAxiom ht hp => stepAxiom ok ht hp
  | .constSpec proof _ _ fresh nd => stepSpec ok proof fresh nd
  | .typeDefn proof _ hn ha hr ne => stepDefn ok proof hn ha hr ne

theorem extendsTheoryOk {c} (ok : TheoryOk (thyOf primitives c)) :
    ∀ {d}, Extends d c → TheoryOk (thyOf primitives d)
  | _, .refl _ => ok
  | _, .cons update h => updatesTheoryOk (extendsTheoryOk ok h) update

end Standard

def standard : Operations := ⟨Standard.primitives, Standard.Extends⟩

theorem preservesStandard : PreservesTheory standard :=
  fun _ _ h ok => Standard.extendsTheoryOk ok h

end Hol2Lean.Candle
