import Hol2Lean.Candle.Monadic.Proof.Typing
import Hol2Lean.Candle.Monadic.Proof.Sequents

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_type H_term H_update h_theory_ok h_updates h_has_type h_init_ctxt h_consts_of_upd
  h_axexts_of_upd h_conexts_of_upd h_is_std_sig)

abbrev TheoryValid (c : Ctx) := h_theory_ok (theoryOf c)

theorem varOk (c n) : h_TYPE c (.Tyvar n) :=
  (Synth.Syntax.type_ok_def.1 n _).mpr trivial

private theorem initEntry {k a} (h : (sigOf h_init_ctxt).2.val k a) :
    a = h_mk_fun_ty (.Tyvar (lit "A")) (h_mk_fun_ty (.Tyvar (lit "A")) h_bool_ty) :=
  match (show firstBinding [(lit "=", h_mk_fun_ty (.Tyvar (lit "A"))
      (h_mk_fun_ty (.Tyvar (lit "A")) h_bool_ty))] k a from h) with
  | .inl ⟨_,e⟩ => e
  | .inr ⟨_,z⟩ => nomatch z

theorem initial : TheoryValid h_init_ctxt :=
  let v := varOk h_init_ctxt (lit "A")
  let b : h_TYPE h_init_ctxt h_bool_ty := appOK.mpr ⟨initStd.2.1,fun _ m => nomatch m⟩
  let eq := arrowOK initStd v (arrowOK initStd v b)
  ⟨fun a m => (show ∃ k, (sigOf h_init_ctxt).2.val k a from m).elim fun _ b =>
     (initEntry b).symm ▸ eq,
   (fun _ m => nomatch (show _ ∈ ([] : List H_term) from m)), initStd⟩

/-- Validity only depends on the declarations that the signature finds. -/
theorem mapType {c d} (p : Preserves (tys c) (tys d)) : ∀ a, h_TYPE c a → h_TYPE d a :=
  Synth.type_induct (fun n _ => varOk _ n) fun _ _ ih h =>
    let k := appOK.mp h
    appOK.mpr ⟨preserveLookup p k.1, fun a m => ih a m (k.2 a m)⟩

theorem mapTerm {c d} (p : Preserves (tys c) (tys d)) (q : Preserves (tms c) (tms d)) :
    ∀ t, h_TERM c t → h_TERM d t
  | .Var _ a, h => mapType p a h
  | .Const n a, h =>
    (Synth.Syntax.term_ok_def.2.1 (sigOf c) n a |>.mp h).elim fun ty k =>
      (Synth.Syntax.term_ok_def.2.1 (sigOf d) n a).mpr
        ⟨ty,preserveLookup q k.1,mapType p a k.2.1,k.2.2⟩
  | .Comb f x, h => ⟨mapTerm p q f h.1, mapTerm p q x h.2.1, h.2.2⟩
  | .Abs v b, h =>
    (Synth.Syntax.term_ok_def.2.2.2 (sigOf c) v b |>.mp h).elim fun n k => k.elim fun a i =>
      (Synth.Syntax.term_ok_def.2.2.2 (sigOf d) v b).mpr
        ⟨n,a,i.1,mapType p a i.2.1,mapTerm p q b i.2.2⟩

/-- A valid update cannot shadow any previous type or constant declaration. -/
theorem liftType {c u} (step : h_updates u c) : ∀ a, h_TYPE c a → h_TYPE (u::c) a :=
  mapType (bindings step).1

theorem liftTerm {c u} (step : h_updates u c) : ∀ t, h_TERM c t → h_TERM (u::c) t :=
  mapTerm (bindings step).1 (bindings step).2

theorem newStd {c u} (step : h_updates u c) (ok : TheoryValid c) : h_is_std_sig (sigOf (u::c)) :=
  preserveStd (c := u::c) (d := c) (.head ⟨u,rfl,step⟩ .refl) ok.2.2

private theorem rangeAppend {xs : List (MLString × H_type)} {P : H_type → Prop}
    (prev : ∀ n a, firstBinding xs n a → P a) : ∀ ds, (∀ p ∈ ds, P p.2) →
    ∀ n a, firstBinding (ds ++ xs) n a → P a
  | [], _ => prev
  | p :: ds, h => fun n a m =>
    m.elim (fun head => head.2.symm ▸ h p List.mem_cons_self)
      (fun tail => rangeAppend prev ds (fun q hq => h q (.tail p hq)) n a tail.2)

def NewFacts (c : Ctx) (u : H_update) :=
  (∀ p ∈ h_consts_of_upd u, h_TYPE (u::c) p.2) ∧
  every (Valid (sigOf (u::c))) (h_axexts_of_upd u ++ h_conexts_of_upd u)

/-- Factor out the old part of the theory. Each update only has to check
    its own new declarations and formulas in the enlarged signature. -/
theorem extend {u c} (ok : TheoryValid c) (step : h_updates u c)
    (fresh : NewFacts c u) : TheoryValid (u::c) :=
  let prev : ∀ n a, firstBinding (tms c) n a → h_TYPE (u::c) a :=
    fun n a m => liftType step a (ok.1 a ⟨n,m⟩)
  ⟨fun a m => (show ∃ k, (sigOf (u::c)).2.val k a from m).elim fun k e =>
      rangeAppend prev _ fresh.1 k a e,
    fun t m =>
      (List.mem_append.mp (show t ∈ (h_axexts_of_upd u ++ h_conexts_of_upd u) ++
          (c.map fun x => h_axexts_of_upd x ++ h_conexts_of_upd x).flatten from m)).elim
        (fun h => ⟨(fresh.2 t h).ok,(fresh.2 t h).bool⟩)
        (fun h => let old := ok.2.1 t h; ⟨liftTerm step t old.1,old.2⟩),
    newStd step ok⟩

theorem declared {c n a} (entry : (sigOf c).2.val n a) (ok : h_TYPE c a) :
    Typed (readSig (sigOf c)) (readTerm (.Const n a)) (readType a) :=
  ⟨.const (readBinding (s := sigOf c) ((flookup_eq _ _ _).mpr entry))
     ((readTypeOk _ _).mp ok) ⟨[],(typeSubstNil _).symm⟩, .const⟩

theorem newAxiom {c p} (step : h_updates (.NewAxiom p) c)
    (ht : h_has_type p h_bool_ty) (h : h_TERM c p) : NewFacts c (.NewAxiom p) :=
  ⟨(fun _ m => nomatch m), fun t m =>
    (show t = p from List.mem_singleton.mp m).symm ▸ validOf (liftTerm step p h) ht⟩

theorem newConstant {c n a} (step : h_updates (.NewConst n a) c) (ty : h_TYPE c a) :
    NewFacts c (.NewConst n a) :=
  ⟨(fun _ m => (List.mem_singleton.mp m).symm ▸ liftType step a ty), fun _ m => nomatch m⟩

theorem newType (c n k) : NewFacts c (.NewType n k) :=
  ⟨(fun _ m => nomatch m), fun _ m => nomatch m⟩

end Hol2Lean.Candle.Monadic.Proof
