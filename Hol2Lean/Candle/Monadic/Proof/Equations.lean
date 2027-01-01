import Hol2Lean.Candle.Monadic.Proof.Alpha

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_typeof h_term_ok h_proves h_equation h_TYPE_SUBST h_ACONV h_TERM_UNION)

private theorem eqScheme (i) :
    h_TYPE_SUBST i (eqTy (.Tyvar (lit "A"))) = eqTy (h_TYPE_SUBST i (.Tyvar (lit "A"))) := by
  simp [eqTy, h_mk_fun_ty, h_bool_ty, h_TYPE_SUBST]

/-- Recognizing the name "=" is sufficient only because the declaration
    and the application force the type of the constant. -/
theorem eqHead {c a x} (std : Synth.h_is_std_sig (sigOf c))
    (h : h_TERM c (.Comb (.Const (lit "=") a) x)) : a = eqTy (h_typeof x) := by
  obtain ⟨scheme, entry, _, i, e⟩ :=
    (Synth.Syntax.term_ok_def.2.1 (sigOf c) _ _).mp h.1
  have decl : scheme = eqTy (.Tyvar (lit "A")) := Option.some.inj (entry.symm.trans std.2.2)
  rw [decl, eqScheme] at e
  subst a
  obtain ⟨b,hb⟩ := readWell.mp (show Synth.h_welltyped (.Comb (.Const (lit "=") _) x) from h.2.2)
  have app : Typed (readSig (sigOf c)) (.comb (.const (lit "=") _) (readTerm x)) b :=
    ⟨(readOk _ _).mp h,hb⟩
  obtain ⟨_,f,arg⟩ := app.parts
  exact congrArg eqTy (typeInj.mp ((congrArg domain f.type).trans
    (arg.type.symm.trans (readTypeof x).symm)))

private theorem sameType {s x y} (eq : Valid s (h_equation x y)) : h_typeof x = h_typeof y :=
  typeInj.mp ((readTypeof x).trans ((parts eq).2.type.symm.trans (readTypeof y).symm))

private theorem unionNil (l) : h_TERM_UNION l [] = l := by cases l <;> rw [h_TERM_UNION]

private theorem nilUnion (l) : h_TERM_UNION [] l = l := by rw [h_TERM_UNION]

/-- Apply the equality constant to both sides, then apply both resulting
    functions to z. Neither reflexivity premise contributes hypotheses. -/
private theorem rightArg {c l x y z}
    (xy : h_proves (theoryOf c,l) (h_equation x y))
    (hz : h_TERM c z) (e : h_typeof x = h_typeof z) :
    h_proves (theoryOf c,l) (h_equation (h_equation x z) (h_equation y z)) := by
  let wf := sequentTyped xy
  let op := equals (h_typeof x)
  have ok : h_TERM c (.Comb op x) := wf.2.1.ok.1
  have xz := eqTerm wf.1.2.2 ok.2.1 hz e
  have reflOp := Synth.Syntax.proves_REFL op (theoryOf c) ⟨wf.1,ok.1⟩
  have app := Synth.Syntax.proves_MK_COMB [] l op x op y (theoryOf c) ⟨reflOp,xy,ok.2.2⟩
  rw [nilUnion] at app
  have reflZ := Synth.Syntax.proves_REFL z (theoryOf c) ⟨wf.1,hz⟩
  have both := Synth.Syntax.proves_MK_COMB l [] (.Comb op x) z (.Comb op y) z (theoryOf c)
    ⟨app,reflZ,xz.2.2⟩
  rw [unionNil] at both
  have right : H_term.Comb (.Comb op y) z = h_equation y z :=
    congrArg (fun a => H_term.Comb (.Comb (equals a) y) z) (sameType wf.2.1)
  rw [right] at both
  exact both

theorem symmetry {c l x y} (xy : h_proves (theoryOf c,l) (h_equation x y)) :
    h_proves (theoryOf c,l) (h_equation y x) := by
  let wf := sequentTyped xy
  have hx : h_TERM c x := wf.2.1.ok.1.2.1
  have reflX := Synth.Syntax.proves_REFL x (theoryOf c) ⟨wf.1,hx⟩
  have h := Synth.Syntax.proves_EQ_MP l [] _ _ _ (theoryOf c)
    ⟨rightArg xy hx rfl,reflX,alphaRefl _⟩
  rwa [unionNil] at h

/-- Turn x = m into (m = z) = (x = z) before EQ_MP. This keeps the
    hypotheses of the first input on the left of TERM_UNION. -/
theorem transEquation {c l r x m n z}
    (first : h_proves (theoryOf c,l) (h_equation x m))
    (second : h_proves (theoryOf c,r) (h_equation n z))
    (mid : h_ACONV m n) :
    h_proves (theoryOf c,h_TERM_UNION l r) (h_equation x z) :=
  let wf := (sequentTyped second).2.1
  let e := typeInj.mp ((readTypeof m).trans ((alphaType mid).trans (readTypeof n).symm))
  let step := rightArg (symmetry first) (z := z) wf.ok.2.1 (e.trans (sameType wf))
  let head : h_ACONV (equals (h_typeof m)) (equals (h_typeof n)) :=
    e ▸ alphaRefl _
  let eq : h_ACONV (h_equation m z) (h_equation n z) :=
    alphaComb (alphaComb head mid) (alphaRefl z)
  Synth.Syntax.proves_EQ_MP l r _ _ _ (theoryOf c) ⟨step,second,eq⟩

end Hol2Lean.Candle.Monadic.Proof
