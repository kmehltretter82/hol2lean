import Hol2Lean.CakeML.ReferenceTable
import Hol2Lean.CakeML.EvalSound

namespace Hol2Lean.CakeML.Ref

theorem single (s : State α) (env : Env) (e : Expr) :
    evaluate s env [e] =
      match evalOne e s env with
      | (s',r) => (s',listResult r) := by
  rw [consEval]
  rcases h : evalOne e s env with ⟨_,_ | _⟩ <;> rfl

theorem evalLength {s s' : State α} {env es vs} (h : evaluate s env es = (s',.val vs)) :
    vs.length = es.length := by
  induction es generalizing s vs
  case cons e es ih =>
    rw [consEval] at h
    rcases hv : evalOne e s env with ⟨mid,v|err⟩ <;> simp [hv] at h
    rcases hr : evaluate mid env es with ⟨last,vals|err⟩ <;> simp [hr] at h
    obtain ⟨rfl,rfl⟩ := h
    exact congrArg Nat.succ (ih hr)
  simp [evaluate,sequence] at h
  exact congrArg List.length h.2

end Hol2Lean.CakeML.Ref

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def proofs : List (String × String) := [
  ("ref_evaluate_lit","intro s e l
  rw [single,(unfoldClock s _ _).1,layer]; rfl"),
  ("ref_evaluate_fun","intro s env x body
  rw [single,(unfoldClock s _ _).1,layer]; rfl"),
  ("ref_evaluate_var","intro s env x
  rw [single,(unfoldClock s _ _).1,layer]
  dsimp only
  rw [resolveEq]
  cases nsLookup env.v x <;> rfl"),
  ("ref_evaluate_let","intro s env x a b
  rw [single,(unfoldClock s _ _).1,layer,single]
  simp only [← evalFixed]
  rcases h : evalOne a s env with ⟨mid,v|err⟩ <;> first | rfl | exact (single _ _ _).symm"),
  ("ref_evaluate_app","intro s env op es ops
  have other : op ≠ .call := by rcases ops with rfl | rfl | rfl <;> nofun
  have notPtrEq : op ≠ .ptrEq := by rcases ops with rfl | rfl | rfl <;> nofun
  rw [single,evalApp]
  rcases h : evaluate s env es.reverse with ⟨mid,vs|err⟩
  · simp only [dispatch,other,notPtrEq,ite_false,applyOp,pairCase,resultCase]
    rcases hr : doApp (mid.refs,mid.ffi) op vs.reverse with _|⟨⟨_,_⟩,_⟩ <;> rfl
  · rfl"),
  ("ref_evaluate_length","exact fun _ _ _ _ _ h => evalLength h"),
  ("evaluate_nil","exact fun _ _ => rfl"),
  ("evaluate_cons","intro s env e es
  rw [consEval,single]
  rcases h : evalOne e s env with ⟨mid,v|err⟩
  · simp only [pairCase,resultCase,listResult]
    rcases hr : evaluate mid env es with ⟨_,_|_⟩ <;> rfl
  · rfl"),
  ("evaluate_sing","intro s env e s' vs h
  have one := evalLength h
  exact List.length_eq_one_iff.mp one"),
  ("list_result_def","exact ⟨fun _ => rfl,fun _ => rfl⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refEvaluation] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
