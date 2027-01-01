import Hol2Lean.CakeML.ReferenceTable
import Hol2Lean.CakeML.EvalSound

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def proofs : List (String × String) := [
  ("ref_op_sound", "rintro c m vs op ts t store ffi ⟨ok,ops,hs,hop,free,args⟩
  have other : op ≠ .call := by rcases ops with rfl | rfl | rfl <;> nofun
  have ordered := revRel args
  rw [List.reverse_reverse] at ordered
  obtain ⟨f,s,v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs other hop free ordered
  exact ⟨f,s,ffi,.val v,ext,typed,run,hv⟩"),
  ("ref_evaluate_sound", "rintro s env es r s' g ts m c ⟨run,hg,ok,he,_,hs,typed⟩
  cases evaluateSound (d := .empty) (n := 0) ok ⟨hg,trivial,rfl⟩ hs he (fun ne => (ne rfl).elim) typed with
  | success f store ticks vs ext out eq values _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,rfl,rfl,nofun,fun _ e => Result.val.inj e ▸ values⟩
  | raised f store ticks v ext out eq _ _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,rfl,rfl,nofun,fun _ => nofun⟩
  | timeout f store ext out eq _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,rfl,rfl,nofun,fun _ => nofun⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refSoundness] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
