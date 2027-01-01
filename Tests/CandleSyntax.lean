import Hol2Lean.Candle.Faithful.Statement

/- Controls for Candle's syntax. HOL4's equations must be false for wrong
   Lean definitions, and the kernel must reject wrong emitted text. -/
namespace Hol2Lean.Candle.Faithful.Controls
open Lean Elab Command Classical Standard
open scoped Hol2Lean.Replay

def others (x : Statements.Export) (targets : List String) : List String :=
  (x.names.splitOn "\n").filter fun n => !targets.contains n && !n.isEmpty

def swap (constant lean : String) (l : List (String × String)) : List (String × String) :=
  l.map fun (k, v) => if k == constant then (k, lean) else (k, v)

/-- An earlier version of `instCore`. It put the variable `Var x a` rebuilt
    from `destVar v` in the environment, where HOL4 puts the binder `v`. -/
def oldInstCore (i : TySub) (e : Bindings) : Term → InstResult
  | .var n a => instVar i e n a
  | .const n a => .result (.const n (typeSubst i a))
  | .comb f x => instApp (oldInstCore i e f) (oldInstCore i e x)
  | .abs v t =>
    let x := (destVar v).1
    let a := (destVar v).2
    instAbs i x a (oldInstCore i (push i e x a) t) (fun _ => oldInstCore i [] t)
      (fun y => oldInstCore i (push i e y a) (rename x y a t))
termination_by t => depth t
decreasing_by
  all_goals simp [depth, renameDepth, Nat.lt_succ_iff, Nat.le_max_left, Nat.le_max_right]
def oldInstCoreOf (e : Bindings) (i : TySub) (t : Term) : InstResult := oldInstCore i e t

/-- Shorter names first, as in some other HOL kernels. -/
def badNameLt (x y : MLString) : Prop :=
  x.bytes.length < y.bytes.length ∨ (x.bytes.length = y.bytes.length ∧ nameLt x y)

/-- Forgets that an abstraction binds its variable. -/
def badFreeIn (v : Term) : Term → Prop
  | .var x a => Term.var x a = v
  | .const x a => Term.const x a = v
  | .comb f x => badFreeIn v f ∨ badFreeIn v x
  | .abs _ t => badFreeIn v t

def wrongMeanings : List (String × String) :=
  swap "HOL4.holSyntax.INST_CORE" "oldInstCoreOf" <| swap "HOL4.mlstring.mlstring_lt" "badNameLt" <|
    swap "HOL4.holSyntax.VFREE_IN" "badFreeIn" symbols
def wrong : Statements.Symbols := {table with constants := wrongMeanings}

namespace Wrong
set_option linter.all false in
run_cmd do
  Statements.defineTable wrong
  let T ← ofExcept (wrong.table (← getCurrNamespace))
  Statements.stateAll definitions T (skip := others definitions ["INST_CORE_def", "VFREE_IN_def"])
  Statements.stateAll library T (skip := others library ["mlstring_mlstring_lt_inv_image"])
end Wrong

example : ¬Wrong.VFREE_IN_def := by
  intro h
  have := h.2.2.2 (.var default default) (.var default default) (.var default default)
  simp [badFreeIn] at this

example : ¬Wrong.mlstring_mlstring_lt_inv_image := by
  intro h
  have := congrFun (congrFun h (.implode [98])) (.implode [97, 97])
  simp [badNameLt, invImage, stringLt, charLt] at this

/-- On an abstraction whose binder is a constant, HOL4 renames the binder. -/
example : ¬Wrong.INST_CORE_def := by
  intro h
  let x : MLString := default
  let a : HolType := .tyvar default
  have step := h.2.2.2 (.const x a) [] (.var x a) []
  have sub : typeSubst [] a = a := by simp [a, typeSubst, substVar]
  have env (p : Bindings) (y : MLString) : oldInstCoreOf p [] (.var y a) = instVar [] p y a := by
    rw [oldInstCoreOf, oldInstCore]
  have old : oldInstCoreOf [] [] (.abs (.const x a) (.var x a)) = .result (.abs (.var x a) (.var x a)) := by
    rw [oldInstCoreOf, oldInstCore]
    have : oldInstCore [] (push [] [] x a) (.var x a) = .result (.var x a) := by
      rw [oldInstCore]
      simp [instVar, Matches, push, after, Standard.lookup, sub]
    show instAbs [] x a (oldInstCore [] (push [] [] x a) (.var x a)) _ _ = _
    rw [this]
    simp [instAbs, after, sub]
  have root : oldInstCoreOf [] [] (.var x a) = .result (.var x a) := by
    rw [env]
    simp [instVar, Matches, after, Standard.lookup, sub]
  have first : oldInstCoreOf [(.const x a, .var x a)] [] (.var x a) = .clash (.var x a) := by
    rw [env]
    simp [instVar, Matches, after, Standard.lookup, sub]
  let y := variantOf (.var x a) x.bytes a
  have renamed : vsubst [(.var y a, .var x a)] (.var x a) = .var y a := by
    simp [vsubst, Standard.lookup]
  have second : oldInstCoreOf [(.var y a, .var y a)] [] (.var y a) = .result (.var y a) := by
    rw [env]
    simp [instVar, Matches, after, Standard.lookup, sub]
  have new : y ≠ x := fun e => variantFresh (.var x a) (.implode x.bytes) a (congrArg (Term.var · a) e.symm)
  have dest : destVar (.const x a) = (x, a) := rfl
  simp only [letIn, uncurry, dest, sub, first, root, isResult, clashed, Result.value, cond, old] at step
  simp only [not_true_eq_false, ite_false] at step
  change _ = ite (isResult (oldInstCoreOf [(.var y a, .var y a)] [] (vsubst [(.var y a, .var x a)] (.var x a)))) _ _ at step
  rw [renamed, second] at step
  simp [isResult, Ne.symm new] at step

/- Wrong emitted text. The renderer uses another Lean name than the table. -/
def misrender (constant lean target : String) : CommandElabM Unit := do
  let T ← ofExcept (table.table `Hol2Lean.Candle.Faithful.Table)
  let constants := T.interp.constants.map fun (n, t, l) => if n == constant then (n, t, lean) else (n, t, l)
  Statements.stateAll definitions {T with interp := {T.interp with constants}} (skip := others definitions [target])

def rejects (expected : String) (x : CommandElabM Unit) : CommandElabM Unit := do
  let saved ← get
  let error ← try x; pure none catch e => pure (some (← e.toMessageData.toString))
  let logged ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
  set saved
  unless (error.toList ++ logged).any fun e => (e.splitOn expected).length > 1 do
    throwError "expected an error with {repr expected}, got {error.toList ++ logged}"

namespace Misrendered
set_option linter.all false in
run_cmd do
  rejects "(kernel)" (misrender "HOL4.holSyntax.INST_CORE" "oldInstCoreOf" "INST_def")
  rejects "(kernel)" (misrender "HOL4.holSyntax.TERM_UNION" "List.append" "proves_rules")
end Misrendered

run_cmd do
  let T ← ofExcept (table.table `Hol2Lean.Candle.Faithful.Table)
  rejects "missing obligation VARIANT_PRIMES_def" (Alignment.audit T
    [⟨"holSyntaxLibrary", library, `Hol2Lean.Candle.Faithful.Library, []⟩] Mappings.handwritten)

end Hol2Lean.Candle.Faithful.Controls
