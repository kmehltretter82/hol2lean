import Hol2Lean.HOL4
import Hol2Lean.Replay
import Hol2Lean.Decoder

namespace Hol2Lean.Candle.Source

open Hol2Lean.Term Hol2Lean.Ty

def ctxt := Ty.list (.named "HOL4.holSyntax.update")
def tm := named "HOL4.holSyntax.term"
def state := named "HOL4.holKernel.hol_refs"
def thm := named "HOL4.holKernel.thm"
def result := binary "HOL4.ml_monadBase.exc" thm (named "HOL4.holKernel.hol_exn")
def output := binary "HOL4.pair.prod" result state
def equality (a : Ty) := fn a (fn a bool)
def relation (a : Ty) := fn ctxt (fn a bool)
def prog := fn tm (fn state output)
def pairTy := fn result (fn state output)
def successTy := fn thm result

private def mono (n : String) (a : Ty) := declared n a a
private def pair :=
  let a := param "'a"
  let b := param "'b"
  declared "HOL4.pair.," (fn a (fn b (binary "HOL4.pair.prod" a b))) pairTy
private def success :=
  let a := param "'a"
  let b := param "'b"
  declared "HOL4.ml_monadBase.M_success" (fn a (binary "HOL4.ml_monadBase.exc" a b)) successTy

def validResult : Term :=
  let th := bound 0 thm
  let imp := const "HOL4.min.==>" (fn bool (fn bool bool))
  let thmOk := mono "HOL4.holKernelProof.THM" (relation thm)
  let ok := app (app thmOk (free ⟨"defs", ctxt⟩)) th
  app (app imp ((free ⟨"res", result⟩).eq (app success th))) ok

/-- Transcribed from the statement of holKernelProof.REFL_thm, independently
    of the article, its type inventory and its choice of bound variable. -/
def expected : Seq :=
  let defs := free ⟨"defs", ctxt⟩
  let t := free ⟨"tm", tm⟩
  let s := free ⟨"s", state⟩
  let after := free ⟨"s'", state⟩
  let r := free ⟨"res", result⟩
  let both := const "HOL4.bool./\\\\" (fn bool (fn bool bool))
  let imp := const "HOL4.min.==>" (fn bool (fn bool bool))
  let all := const "HOL4.bool.!" (fn (fn thm bool) bool)
  let refl := mono "HOL4.holKernel.REFL" prog
  let termOk := mono "HOL4.holKernelProof.TERM" (relation tm)
  let stateOk := mono "HOL4.holKernelProof.STATE" (relation state)
  let run := (app (app refl t) s).eq (app (app pair r) after)
  let pre := app (app both (app (app termOk defs) t))
    (app (app both (app (app stateOk defs) s)) run)
  let post := app (app both (after.eq s)) (app all (lam thm validResult))
  ⟨[], app (app imp pre) post⟩

/-- The two theorem inputs of holKernelProof.TRANS_thm are checked in
    the same context. Its postcondition is shared with REFL_thm. -/
def expectedTrans : Seq :=
  let defs := free ⟨"defs", ctxt⟩
  let left := free ⟨"th1", thm⟩
  let right := free ⟨"th2", thm⟩
  let s := free ⟨"s", state⟩
  let after := free ⟨"s'", state⟩
  let r := free ⟨"res", result⟩
  let both := const "HOL4.bool./\\\\" (fn bool (fn bool bool))
  let imp := const "HOL4.min.==>" (fn bool (fn bool bool))
  let all := const "HOL4.bool.!" (fn (fn thm bool) bool)
  let trans := mono "HOL4.holKernel.TRANS" (fn thm (fn thm (fn state output)))
  let ok := app (mono "HOL4.holKernelProof.THM" (relation thm)) defs
  let stateOk := mono "HOL4.holKernelProof.STATE" (relation state)
  let run := (app (app (app trans left) right) s).eq (app (app pair r) after)
  let pre := app (app both (app ok left)) (app (app both (app ok right))
    (app (app both (app (app stateOk defs) s)) run))
  let post := app (app both (after.eq s)) (app all (lam thm validResult))
  ⟨[], app (app imp pre) post⟩

private def names (s : String) : Term → Bool
  | .declared n .. => n == s
  | .app f x => names s f || names s x
  | .lam _ b | .defined _ _ b => names s b
  | _ => false

structure Target (m : Machine) where
  entry : Export
  exported : entry ∈ m.exports.toList
  exact : entry.proof.seq = expected

structure Article (bytes : ByteArray) where
  interp : Render.Interpretation
  checked : CheckedArticle bytes [] interp.vocabulary
  target : Target checked.machine

/-- The REFL definition and THM definition can enter separately. An imported
    result already relating the two would bypass the derivation. -/
def checkTarget (m : Machine) : Check (Target m) := do
  match he : m.exports.toList with
  | [e] =>
    unless m.stack.isEmpty && m.definitions.isEmpty do throw "unexpected residual stack or definition"
    if hs : e.proof.seq = expected then
      for a in m.assumptions do
        let terms := a.goal :: a.hyps
        if terms.any (names "HOL4.holKernel.REFL") && terms.any (names "HOL4.holKernelProof.THM") then
          throw "Candle REFL and THM in the same import"
      unless (m.closure e.proof).size == m.nodes.size do throw "unreachable inference in Candle article"
      return ⟨e, Eq.mpr (congrArg (fun l => e ∈ l) he) List.mem_cons_self, hs⟩
    else throw "expected Candle REFL_thm"
  | _ => throw "expected a single Candle export"

end Hol2Lean.Candle.Source
