import Hol2Lean.CakeML.ReferenceTable
import Hol2Lean.CakeML.EvalSound

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def proofs : List (String × String) := [
  ("ref_op_sound", "rintro c m vs op ts t store ffi ⟨ok,ops,hs,hop,free,args⟩
  have ordered := revRel args
  rw [List.reverse_reverse] at ordered
  obtain ⟨f,s,v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs ops hop free ordered
  exact ⟨f,s,ffi,.val v,ext,typed,(typedApp hop _ _).trans run,hv⟩"),
  ("ref_evaluate_sound", "rintro s env es r s' g ts m c ⟨run,hg,ok,he,_,hs,typed⟩
  cases evaluateSound (d := .empty) (n := 0) ok ⟨hg,trivial,rfl⟩ hs he (fun ne => (ne rfl).elim) typed with
  | success f s'' vs ext out nt ne eq values _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,nofun,fun _ e => Result.val.inj e ▸ values⟩
  | raised f s'' v ext out nt ne eq _ _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,nofun,fun _ => nofun⟩
  | stopped f s'' a ext out nt ne fine eq _ =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
    exact ⟨f,out,ext,nt,ne,fun e => by cases e; exact fine rfl,fun _ => nofun⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refSoundness] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
