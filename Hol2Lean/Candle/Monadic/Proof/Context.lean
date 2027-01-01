import Hol2Lean.Candle.Monadic.Proof.Definitions

namespace Hol2Lean.Candle.Monadic.Proof
open Synth (h_updates)

private theorem updateFacts {c u} (h : h_updates u c) :
    TheoryValid c → h_updates u c → NewFacts c u :=
  h (fun u c => TheoryValid c → h_updates u c → NewFacts c u)
    ⟨fun _ _ hp _ step => newAxiom step hp.1 hp.2,
     fun _ _ _ hp _ step => newConstant step hp.2,
     fun _ _ _ hp _ step => specification step hp.1 hp.2.2.2.2,
     fun k c n _ _ _ => newType c n k,
     fun _ _ _ _ _ _ hp ok step => typeDefinition step ok hp.1 hp.2.2.2.2.2⟩

theorem updatesValid {c u} (step : h_updates u c) (ok : TheoryValid c) : TheoryValid (u::c) :=
  extend ok step (updateFacts step ok step)

theorem extendsValid {c d} (h : Synth.h_extends c d) : TheoryValid d → TheoryValid c :=
  match h with
  | .refl => id
  | .head ⟨_,rfl,step⟩ tail => fun hd => updatesValid step (extendsValid tail hd)

/-- Every generated CONTEXT determines a well-formed HOL theory. -/
theorem contextTheoryOk {c} (h : h_CONTEXT c) : Synth.h_theory_ok (theoryOf c) :=
  extendsValid h initial

/-- REFL preserves the entire state. Every successful return is derivable
    in the generated theory of that state. -/
theorem reflDerivable {c t s r s'}
    (ht : h_TERM c t) (hs : h_STATE c s) (run : h_REFL t s = (r, s')) :
    s' = s ∧ ∀ th, r = .success th → h_THM c th :=
  let e := run.symm.trans (reflResult ht hs).1
  ⟨congrArg Prod.snd e, fun _ h =>
    let eq := Exc.success.inj (h.symm.trans (congrArg Prod.fst e))
    eq.symm ▸ (show h_THM c (.Sequent [] (Synth.h_equation t t)) from
      Synth.Syntax.proves_REFL t (theoryOf c) ⟨contextTheoryOk hs.2.1,ht⟩)⟩

end Hol2Lean.Candle.Monadic.Proof
