import Hol2Lean.Candle.Monadic.Proof.Extension

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type H_update h_typeof h_proves h_updates h_VSUBST h_equation h_tvars)

abbrev WitnessList := List (MLString × H_term)

private noncomputable def witness (p : MLString × H_term) :=
  h_equation (.Var p.1 (h_typeof p.2)) p.2

private noncomputable def decl (p : MLString × H_term) := (p.1,h_typeof p.2)

private noncomputable def repl (p : MLString × H_term) :=
  (H_term.Const p.1 (h_typeof p.2), H_term.Var p.1 (h_typeof p.2))

private theorem firstNew (xs) : ∀ {ws : WitnessList}, (ws.map Prod.fst).Nodup →
    ∀ p ∈ ws, firstBinding (ws.map decl ++ xs) p.1 (h_typeof p.2)
  | [], _, _, h => nomatch h
  | _::_, d, p, m =>
    let nd := List.nodup_cons.mp d
    (List.mem_cons.mp m).elim (fun e => e.symm ▸ Or.inl ⟨rfl,rfl⟩)
      fun t => .inr ⟨fun e => nd.1 (List.mem_map.mpr ⟨p,t,e⟩), firstNew xs nd.2 p t⟩

private theorem variableType {s x a} (h : TermOk s (.var x a)) : TypeOk s.1 a :=
  match h with | .var ht => ht

private theorem replacements {ws : WitnessList} {c : Ctx} {p}
    (nd : (ws.map Prod.fst).Nodup) (types : ∀ q ∈ ws, h_TYPE (.ConstSpec ws p :: c) (h_typeof q.2)) :
    GoodEnv (sigOf (.ConstSpec ws p :: c)) (ws.map repl) :=
  fun _ u m => (List.mem_map.mp m).elim fun q k =>
    let entry : (sigOf (.ConstSpec ws p :: c)).2.val q.1 (h_typeof q.2) := firstNew (tms c) nd q k.1
    let con := declared entry (types q k.1)
    let e : H_term.Const q.1 (h_typeof q.2) = u := congrArg Prod.fst k.2
    ⟨q.1,_,(congrArg Prod.snd k.2).symm,e ▸ Synth.Syntax.has_type_rules.2.1 _ _,
      e ▸ (readOk _ _).mpr con.1⟩

/-- The witness equations supply types for the new declarations. The
    derived proposition is then instantiated with those constants. -/
theorem specification {c ws p} (step : h_updates (.ConstSpec ws p) c)
    (proof : h_proves (theoryOf c, ws.map witness) p) (nd : (ws.map Prod.fst).Nodup) :
    NewFacts c (.ConstSpec ws p) :=
  let wf := sequentTyped proof
  let d := H_update.ConstSpec ws p :: c
  let types : ∀ q ∈ ws, h_TYPE d (h_typeof q.2) := fun q m =>
    let h := wf.2.2 _ (List.mem_map.mpr ⟨q,m,rfl⟩)
    let x := (parts (x := .Var q.1 (h_typeof q.2)) (y := q.2) h).1
    liftType step _ ((readTypeOk _ _).mpr (variableType x.1))
  let prop : Valid (sigOf d) p := validOf (liftTerm step p wf.2.1.ok) wf.2.1.bool
  let ax := substValid (replacements nd types) p prop
  ⟨fun q m => (List.mem_map.mp (show q ∈ ws.map decl from m)).elim fun w k => k.2 ▸ types w k.1,
   fun t m => (show t = h_VSUBST (ws.map repl) p from List.mem_singleton.mp m).symm ▸ ax⟩

private theorem varsList : ∀ l : List H_type,
    (∀ a ∈ l, Synth.h_tyvars a = tyvars (readType a)) →
    l.foldr (fun a xs => listUnion (Synth.h_tyvars a) xs) [] = tyvarsList (l.map readType)
  | [], _ => rfl
  | a::l, ih => by
    rw [List.foldr_cons, List.map_cons, tyvarsList, namesUnion_eq, ih a List.mem_cons_self,
      varsList l (fun _ m => ih _ (.tail _ m))]

private theorem varsType : ∀ a, Synth.h_tyvars a = tyvars (readType a) :=
  Synth.type_induct (fun n => Synth.Syntax.tyvars_def.1 n) fun n l ih => by
    rw [Synth.Syntax.tyvars_def.2, readApp, tyvars]
    exact varsList l ih

private theorem vars : ∀ t, h_tvars t = tvars (readTerm t)
  | .Var _ a | .Const _ a => varsType a
  | .Comb x y | .Abs x y =>
    (congr (congrArg listUnion (vars x)) (vars y)).trans (namesUnion_eq _ _).symm

private noncomputable def parameters (p : H_term) :=
  (stringSort ((h_tvars p).map MLString.bytes)).map MLString.implode

private theorem arity (p) : (parameters p).length = (h_tvars p).length := by
  rw [parameters, ← sortNames_eq, vars]
  exact sortLength (distinct _)

private noncomputable def abstractType (n p) :=
  H_type.Tyapp n ((parameters p).map H_type.Tyvar)

private theorem absTypeOk (c n p abs rep) :
    h_TYPE (.TypeDefn n p abs rep :: c) (abstractType n p) :=
  let len := (List.length_map H_type.Tyvar (as := parameters p)).trans (arity p)
  appOK.mpr ⟨(flookup_eq _ _ _).mpr (.inl ⟨rfl,len⟩),
    fun _ m => (List.mem_map.mp m).elim fun x h => h.2 ▸ varOk _ x⟩

private theorem readDomain : ∀ a, readType (Synth.h_domain a) = domain (readType a)
  | .Tyvar _ => rfl
  | .Tyapp n [] | .Tyapp n (_::_) => by rw [readApp]; rfl

private theorem two {α} {P : α → Prop} {x y : α} (hx : P x) (hy : P y) :
    ∀ z ∈ [x,y], P z := fun _ h => (List.mem_cons.mp h).elim
      (fun e => e.symm ▸ hx) (fun m => (List.mem_singleton.mp m).symm ▸ hy)

/-- The witness determines the representation type. Check both new constants
    and the two inverse laws in the extended signature. -/
theorem typeDefinition {c n p abs rep w}
    (step : h_updates (.TypeDefn n p abs rep) c) (ok : TheoryValid c)
    (proof : h_proves (theoryOf c,[]) (.Comb p w)) (ne : abs ≠ rep) :
    NewFacts c (.TypeDefn n p abs rep) :=
  let pred : Typed (readSig (sigOf c)) (.comb (readTerm p) (readTerm w)) boolTy :=
    (sequentTyped proof).2.1
  pred.parts.elim fun a hp =>
    let d := H_update.TypeDefn n p abs rep :: c
    let A := abstractType n p
    let R := Synth.h_domain (h_typeof p)
    let e : readType R = a := (readDomain _).trans
      ((congrArg domain (readTypeof p)).trans (congrArg domain hp.1.type))
    let ha : h_TYPE d A := absTypeOk c n p abs rep
    let hr : h_TYPE d R :=
      let arg := (hp.2.1.inspect (readStd ok.2.2)).2
      let aty : TypeOk (sigOf c).1 a := hp.2.type ▸ arg
      liftType step R ((readTypeOk _ _).mpr (e.symm ▸ aty))
    let std := newStd step ok
    let aty := arrowOK std hr ha
    let rty := arrowOK std ha hr
    let ca := declared (c := d) (n := abs) (.inl ⟨rfl,rfl⟩) aty
    let cr := declared (c := d) (n := rep) (.inr ⟨Ne.symm ne,.inl ⟨rfl,rfl⟩⟩) rty
    let va := H_term.Var (lit "a") A
    let vr := H_term.Var (lit "r") R
    let ta : Typed (readSig (sigOf d)) (readTerm va) (readType A) :=
      ⟨.var ((readTypeOk _ _).mp ha), .var⟩
    let tr : Typed (readSig (sigOf d)) (readTerm vr) (readType R) :=
      ⟨.var ((readTypeOk _ _).mp hr), .var⟩
    let aa := H_term.Const abs (h_mk_fun_ty R A)
    let rr := H_term.Const rep (h_mk_fun_ty A R)
    let first := makeEq (x := .Comb aa (.Comb rr va)) (y := va) std (ca.comb (cr.comb ta)) ta
    let inner := makeEq (x := .Comb rr (.Comb aa vr)) (y := vr) std (cr.comb (ca.comb tr)) tr
    let pp : Typed (readSig (sigOf d)) (readTerm p) (funTy (readType R) boolTy) :=
      ⟨(readOk _ _).mp (liftTerm step p ((readOk _ _).mpr hp.1.1)), e.symm ▸ hp.1.2⟩
    let second := makeEq (x := .Comb p vr) (y := h_equation (.Comb rr (.Comb aa vr)) vr) std
      (pp.comb tr) inner
    ⟨two (P := fun q : MLString × H_type => h_TYPE d q.2)
       (x := (abs,h_mk_fun_ty R A)) (y := (rep,h_mk_fun_ty A R)) aty rty,
     two (P := Valid (sigOf d)) first second⟩

end Hol2Lean.Candle.Monadic.Proof
