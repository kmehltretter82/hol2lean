import Hol2Lean.Candle.Semantics.Statement
import Tests.CandleProof
import Tests.CandleSession

/- What the earlier test runs say about HOL. The five-operation proof is read
   in an arbitrary model. Dropping its hypothesis, or assuming it as an axiom,
   is refuted. The last checks need no assumption about sets. -/
namespace Hol2Lean.Candle.Semantics.Tests
open Lean Lib Faithful Monadic.Proof Monadic.Session
open Monadic.Proof renaming sigOf → sigIn
open Monadic (h_bool_ty)
open Synth (H_term H_type H_update h_equation h_init_ctxt h_typeof)

private def a := H_type.Tyvar (lit "A")
private def x := H_term.Var (lit "x") a
private def y := H_term.Var (lit "y") a

section
variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

/-- The sequent returned by the run of milestone 1, read in a model. Whenever
    x = y is true, the variables have the same value and y = x is true. -/
theorem fiveOperations (st : IsSetTheory mem) {i : Interp U} (m : Models mem i (theoryOf h_init_ctxt)) {v}
    (hv : IsValuation mem (sigIn h_init_ctxt).1 i.1 v)
    (h : termsem mem (sigIn h_init_ctxt).2 i v (h_equation x y) = trueSet mem) :
    v.2 (lit "x",a) = v.2 (lit "y",a) ∧
      termsem mem (sigIn h_init_ctxt).2 i v (h_equation y x) = trueSet mem :=
  ⟨(equationTrue st (structureOf initial m hv) (eqTerm initStd (x := x) (y := y) (varOk h_init_ctxt _) (varOk h_init_ctxt _) rfl)).mp h,
   (provesSound st (Monadic.Tests.Program.programDerives fun _ => False)).2.2.2.2 i m v
     ⟨hv,fun _ k => List.mem_singleton.mp k ▸ h⟩⟩

/-- Every interpretation has a valuation in which x is true and y is false. -/
private theorem distinguish (st : IsSetTheory mem) {s} {i : Interp U} (hi : IsInterpretation mem s i) :
    ∃ v : Valuation U, IsValuation mem s.1 i.1 v ∧ v.2 (lit "x",a) = trueSet mem ∧ v.2 (lit "y",a) = falseSet mem := by
  obtain ⟨σ,hv⟩ := someVal hi (τ := fun _ => two mem) fun _ => twoInhabited st
  have put {σ n b} (hv : IsValuation mem s.1 i.1 (fun _ => two mem,σ)) (hb : mem b (two mem)) :
      IsValuation mem s.1 i.1 (fun _ => two mem,update (n,a) b σ) :=
    valUpdate hv ((congrArg (mem b) (typesem.eq_1 _ _ _)).mpr hb)
  refine ⟨_,put (n := lit "x") (put (n := lit "y") hv ((memBoolset st).mpr (.inr rfl)))
    ((memBoolset st).mpr (.inl rfl)),updSame _ _ _,?_⟩
  exact (updOther (fun e => absurd (congrArg Prod.fst e) (show lit "x" ≠ lit "y" by decide)) _ _).trans (updSame _ _ _)

/-- The hypothesis of that sequent is needed. -/
example (st : IsSetTheory mem) : ¬Entails mem (theoryOf h_init_ctxt,[]) (h_equation y x) := fun h => by
  have m := initialModel st
  obtain ⟨v,hv,hx,hy⟩ := distinguish st m.1
  have e := (equationTrue st (structureOf initial m hv) (h.2.1 _ List.mem_cons_self)).mp
    (h.2.2.2.2 _ m v ⟨hv,fun _ k => nomatch k⟩)
  exact trueNeFalse st (hx.symm.trans ((show v.2 (lit "y",a) = v.2 (lit "x",a) from e).symm.trans hy))

/-- The second session assumed x = y as an axiom. Its theory has no model. -/
example (st : IsSetTheory mem) (i : Interp U) : ¬Models mem i (theoryOf (.NewAxiom (h_equation x y)::h_init_ctxt)) := fun m => by
  obtain ⟨v,hv,hx,hy⟩ := distinguish st m.1
  have ok : TheoryValid (.NewAxiom (h_equation x y)::h_init_ctxt) := contextOk
    (run_valid _ (initial_valid fun _ => False) (Monadic.Tests.Session.axiomatic_run _)).1
  have e := (equationTrue st (structureOf ok m hv) (ok.2.1 _ List.mem_cons_self).1).mp
    (m.2.2 _ List.mem_cons_self v ⟨hv,fun _ k => nomatch k⟩)
  exact trueNeFalse st (hx.symm.trans ((show v.2 (lit "x",a) = v.2 (lit "y",a) from e).trans hy))

/- The first session defined id and the type box and added no axiom. -/

private noncomputable abbrev final := Monadic.Tests.Session.boxed::Monadic.Tests.Session.declared::h_init_ctxt
private noncomputable def identity := H_term.Const (lit "id") (Monadic.h_mk_fun_ty a a)

/-- Every model of the initial theory grows to one of the final theory, and
    there the constant id denotes the identity function. -/
theorem definedIdentity (st : IsSetTheory mem) {i : Interp U} (m : Models mem i (theoryOf h_init_ctxt)) :
    ∃ i', EqualOn (sigIn h_init_ctxt) i i' ∧ Models mem i' (theoryOf final) ∧
      ∀ v, IsValuation mem (sigIn final).1 i'.1 v → ∀ b, mem b (v.1 (lit "A")) →
        apply mem (termsem mem (sigIn final).2 i' v identity) b = b := by
  have run := Monadic.Tests.Session.trace_run fun _ => False
  obtain ⟨i',same,m'⟩ := runModel st (initial_valid _) run rfl m
  refine ⟨i',same,m',fun v hv b hb => ?_⟩
  have s := runSound st (initial_valid _) run List.mem_cons_self
  have ok := s.2.1 _ List.mem_cons_self
  have e := (equationTrue st (structureOf s.1 m' hv) ok).mp (s.2.2.2.2 i' m' v ⟨hv,fun _ k => nomatch k⟩)
  have set : typesem i'.1 v.1 a = v.1 (lit "A") := typesem.eq_1 _ _ _
  refine (congrArg (apply mem · b) e).trans ?_
  change apply mem (abstract mem (typesem i'.1 v.1 a) (typesem i'.1 v.1 a) _) b = b
  rw [set]
  have value : update (lit "x",a) b v.2 (lit "x",a) = b := updSame _ _ _
  exact (applyAbstract st hb ((congrArg (mem · _) value).mpr hb)).trans value
end

/-- That session is consistent. No premise about sets is left. -/
theorem sessionConsistent : Consistent (theoryOf final) :=
  runConsistent (Monadic.Tests.Session.trace_run fun _ => False) rfl

/-- The premise of the soundness theorems can be met. -/
example : ∃ mem : Nat → Nat → Prop, IsSetTheory mem := ⟨_,finiteSets⟩

run_cmd do
  for n in [``provesSound, ``extendsSound, ``runSound, ``runModel, ``runConsistent, ``consistent, ``finiteSets,
      ``fiveOperations, ``definedIdentity, ``sessionConsistent] do
    discard <| Statements.checkedAxioms n

end Hol2Lean.Candle.Semantics.Tests
