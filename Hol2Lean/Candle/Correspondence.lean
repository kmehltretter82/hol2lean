import Hol2Lean.Candle.Source
import Hol2Lean.Candle.Theory
import Hol2Lean.Decoder
import Hol2Lean.Imports

namespace Hol2Lean.Candle

/-- Agreement at the symbols and free variables of the open export. A model
    supplies its own values. The one HOL binder ranges over sequents. -/
structure Realizes (M : Model) (w : M.World) (o : Operations)
    (defs : Context) (t : Term) (s : Refs) (r : Exc Thm HolExn) (s' : Refs) where
  encode : {α : Type} → α → M.Value
  holds : ∀ p : Prop, M.holds (encode p) ↔ p
  apply : ∀ {α β : Type} (f : α → β) (x : α), M.apply (encode f) (encode x) = encode (f x)
  abstractThm : ∀ (f : Thm → Prop) (g : M.Value → M.Value),
    (∀ x, g (encode x) = encode (f x)) → M.lambda w Source.thm g = encode f
  defsVar : M.free w ⟨"defs", Source.ctxt⟩ = encode defs
  tmVar : M.free w ⟨"tm", Source.tm⟩ = encode t
  sVar : M.free w ⟨"s", Source.state⟩ = encode s
  outVar : M.free w ⟨"s'", Source.state⟩ = encode s'
  resVar : M.free w ⟨"res", Source.result⟩ = encode r
  andSym : M.symbol w "HOL4.bool./\\\\" (Source.equality .bool) = encode And
  impSym : M.symbol w "HOL4.min.==>" (Source.equality .bool) = encode Imp
  allSym : M.symbol w "HOL4.bool.!" (.fn (.fn Source.thm .bool) .bool) = encode (@All Thm)
  eqOutput : M.symbol w "=" (Source.equality Source.output) = encode (@Eq (Exc Thm HolExn × Refs))
  eqRes : M.symbol w "=" (Source.equality Source.result) = encode (@Eq (Exc Thm HolExn))
  eqState : M.symbol w "=" (Source.equality Source.state) = encode (@Eq Refs)
  pairSym : M.symbol w "HOL4.pair.," Source.pairTy = encode (@Prod.mk (Exc Thm HolExn) Refs)
  successSym : M.symbol w "HOL4.ml_monadBase.M_success" Source.successTy =
    encode (@Exc.success Thm HolExn)
  reflSym : M.symbol w "HOL4.holKernel.REFL" Source.prog = encode REFL
  termSym : M.symbol w "HOL4.holKernelProof.TERM" (Source.relation Source.tm) = encode (TERM o)
  stateSym : M.symbol w "HOL4.holKernelProof.STATE" (Source.relation Source.state) = encode (STATE o)
  thmSym : M.symbol w "HOL4.holKernelProof.THM" (Source.relation Source.thm) = encode (THM o)

variable {M : Model} {w : M.World} {o : Operations}
  {defs : Context} {t : Term} {s : Refs} {r : Exc Thm HolExn} {s' : Refs}
  (R : Realizes M w o defs t s r s')

private theorem Realizes.app {α β : Type} {f : α → β} {x : α} {a b : M.Value}
    (hf : a = R.encode f) (hx : b = R.encode x) :
    M.apply a b = R.encode (f x) :=
  (congr (congrArg M.apply hf) hx).trans (R.apply f x)

include R in
theorem correspondence :
    M.TrueAt w Source.expected.goal ↔
      (TERM o defs t ∧ STATE o defs s ∧ REFL t s = (r,s') →
       s' = s ∧ ∀ th, r = .success th → THM o defs th) :=
  let term := R.app (R.app R.termSym R.defsVar) R.tmVar
  let state := R.app (R.app R.stateSym R.defsVar) R.sVar
  let run := R.app (R.app R.eqOutput (R.app (R.app R.reflSym R.tmVar) R.sVar))
    (R.app (R.app R.pairSym R.resVar) R.outVar)
  let pre := R.app (R.app R.andSym term) (R.app (R.app R.andSym state) run)
  let same := R.app (R.app R.eqState R.outVar) R.sVar
  let ok := R.abstractThm (fun th => r = .success th → THM o defs th)
    (fun v => M.eval w (fun _ => v) Source.validResult)
    (fun th => R.app (R.app R.impSym (R.app (R.app R.eqRes R.resVar)
      (R.app R.successSym (rfl : R.encode th = R.encode th))))
      (R.app (R.app R.thmSym R.defsVar) (rfl : R.encode th = R.encode th)))
  let post := R.app (R.app R.andSym same) (R.app R.allSym ok)
  (congrArg M.holds (R.app (R.app R.impSym pre) post)).to_iff.trans (R.holds _)

include R in
theorem ofCheckedExport {bytes} (a : Source.Article bytes)
    (imports : Inputs M a.checked.machine.assumptions) :
    TERM o defs t ∧ STATE o defs s ∧ REFL t s = (r,s') →
      s' = s ∧ ∀ th, r = .success th → THM o defs th :=
  let hv := a.checked.sound M imports a.target.entry a.target.exported
  let valid : M.Valid Source.expected := a.target.exact ▸ hv
  (correspondence R).mp (valid w (fun _ h => nomatch h))

end Hol2Lean.Candle
