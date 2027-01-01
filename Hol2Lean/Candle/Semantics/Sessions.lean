import Hol2Lean.Candle.Semantics.Consistency
import Hol2Lean.Candle.Monadic.Session

/- What a run of the Candle kernel proves about HOL. Every theorem it returns
   is true in every model of its theory, and the definitions it makes never add
   an inconsistency. -/
namespace Hol2Lean.Candle.Semantics
open Lib Faithful Monadic.Proof Monadic.Session
open Monadic.Proof renaming sigOf → sigIn
open Synth (H_term H_update)

variable {U : Type u} [Nonempty U] {mem : U → U → Prop}

theorem contextOk {S : Session} (h : Valid S) : TheoryValid S.context := contextTheoryOk h.state.2.1

/-- A theorem of a valid session is a semantic consequence of its theory. -/
theorem theoremSound (st : IsSetTheory mem) {S : Session} (h : Valid S) {l c} (m : .Sequent l c ∈ S.theorems) :
    Entails mem (theoryOf S.context,l) c := provesSound st (h.sound _ m)

/-- Every theorem left by a run is true in every model of the final theory,
    whether or not the run ended in a failure. -/
theorem runSound (st : IsSetTheory mem) {calls S T r} (h : Valid S) (e : run S calls = (T,r)) {l c}
    (m : .Sequent l c ∈ T.theorems) : Entails mem (theoryOf T.context,l) c :=
  theoremSound st (run_valid calls h e).1 m

theorem axiomMem {c : Ctx} {p} : H_update.NewAxiom p ∈ c ↔ p ∈ assumptions c := by
  rw [assumptions, List.mem_flatten]
  refine ⟨fun h => ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,List.mem_cons_self⟩,fun ⟨_,h,m⟩ => ?_⟩
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp h
  cases u with
  | NewAxiom q => cases List.mem_singleton.mp m; exact k
  | _ => exact nomatch m

/-- If the completed calls add no axiom, every model of the initial theory
    grows to a model of the final one that agrees with it on the old names. -/
theorem runModel (st : IsSetTheory mem) {calls S T r} (h : Valid S) (e : run S calls = (T,r))
    (none : axiomsOf (completed calls r) = []) {i : Interp U} (m : Models mem i (theoryOf S.context)) :
    ∃ i', EqualOn (sigIn S.context) i i' ∧ Models mem i' (theoryOf T.context) := by
  have k := (run_valid calls h e).2
  refine extendsSound st (contextOk h) m k.context fun p a => ?_
  have a := axiomMem.mp a
  rw [k.axioms, none] at a
  exact axiomMem.mpr a

/-- A run from the initial session that adds no axiom leaves a consistent
    theory. This needs no assumption about sets. -/
theorem runConsistent {calls o T r} (e : run (initial o) calls = (T,r)) (none : axiomsOf (completed calls r) = []) :
    Consistent (theoryOf T.context) := by
  obtain ⟨i,_,m⟩ := runModel finiteSets (initial_valid o) e none (initialModel finiteSets)
  exact modelConsistent finiteSets (contextOk (run_valid calls (initial_valid o) e).1) m

end Hol2Lean.Candle.Semantics
