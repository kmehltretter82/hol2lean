import Hol2Lean.CakeML.ReferenceTable
import Hol2Lean.CakeML.EvalSound

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def proofs : List (String × String) := [
  ("ref_op_sound", "rintro c m vs op ts t store ffi ⟨ok,_,hs,hop,free,args⟩
  have ordered := revRel args
  rw [List.reverse_reverse] at ordered
  obtain ⟨f,s,v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs hop free ordered
  exact ⟨f,s,ffi,.val v,ext,typed,run,hv⟩"),
  ("ref_evaluate_sound", "rintro s env es r s' g ts m c ⟨run,hg,ok,he,mono,hs,typed⟩
  obtain ⟨f,store,vs,ext,out,eq,values⟩ := evaluateSound ok.1 hg mono hs he typed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
  exact ⟨f,out,ext,rfl,rfl,nofun,fun _ e => Result.val.inj e ▸ values⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refSoundness] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
