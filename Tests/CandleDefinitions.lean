import Hol2Lean.Candle.Synth.Statement
import Tests.CandleSyntax

namespace Hol2Lean.Candle.Synth.Tests
open Standard Lean Elab Command

/- Both interpretations must certify exactly the same HOL4 terms, including
   the constructors, equations, induction principles and specification. -/
private def compareSources (a b : Name) (facts : List (String × Hol2Lean.Seq)) : CommandElabM Unit := do
  for (n,_) in facts do
    let x := a ++ n.toName
    let y := b ++ n.toName
    unless (← getConstInfo (x ++ `source)).value! == (← getConstInfo (y ++ `source)).value! do
      throwError "source mismatch for {n}"
    for k in [x,y] do discard <| getConstInfo (k ++ `holds)

private def countConditions : Hol2Lean.Term → Nat
  | .app (.app (.const "HOL4.bool./\\\\" _) l) r => countConditions l + countConditions r
  | _ => 1

run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Synth.Table)
  let all ← ofExcept (Faithful.definitions.read T)
  let external := all.filter fun (n,_) => !Faithful.internal.contains n
  unless external.length == 120 && Faithful.internal == internalFacts do throwError "changed syntax coverage"
  unless p.datatypes.length == 3 && p.constructors.length == 11 && p.defs.length == 49 &&
      (p.defs.filter (·.measure.isSome)).length == 9 do throwError "incomplete generated model"
  compareSources `Hol2Lean.Candle.Faithful.Syntax `Hol2Lean.Candle.Synth.Syntax external
  let lib ← ofExcept (Faithful.library.read T)
  unless lib.length == 97 do throwError "changed library coverage"
  compareSources `Hol2Lean.Candle.Faithful.Library `Hol2Lean.Candle.Synth.Library lib
  let ends ← ofExcept (termination.read T)
  unless ends.length == 11 do throwError "changed termination coverage"
  for (n,_) in ends do discard <| getConstInfo (`Hol2Lean.Candle.Synth.Ends ++ n.toName ++ `holds)
  let some e := ends.lookup "INST_CORE_termination" | throwError "no INST_CORE measure"
  let .app (.app _ _) conditions := e.goal | throwError "no termination conditions"
  unless countConditions conditions == 5 do throwError "expected all five INST_CORE calls"
  if (Definitions.measure conditions).isOk then throwError "accepted conditions without WF"
  let bad : Statements.Export := {termination with names := termination.names.replace "INST_CORE_termination" "bogus_termination"}
  Faithful.Controls.rejects "unused termination theorem" (ofExcept (Definitions.generate config Faithful.definitions bad) *> pure ())

/- A different predicate in the emitted text must not certify against the
   generated table, even though its type still matches. -/
def wrong (_ _ : H_term) : Prop := False

namespace Wrong
set_option linter.all false in
run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Synth.Table)
  let constants := T.interp.constants.map fun (k,t,v) =>
    (k,t,if k == "HOL4.holSyntax.VFREE_IN" then "wrong" else v)
  let changed := {T with interp := {T.interp with constants}}
  let skip := Faithful.Controls.others Faithful.definitions ["VFREE_IN_def"]
  Faithful.Controls.rejects "(kernel)" (Statements.stateAll Faithful.definitions changed skip)
end Wrong

/- A direct semantic comparison for nested recursion. -/
def toHand : H_type → HolType
  | .Tyvar x => .tyvar x
  | .Tyapp x l => .tyapp x (l.map toHand)
termination_by t => sizeOf t
decreasing_by
  simp only [H_type.Tyapp.sizeOf_spec]
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  omega

private theorem lookup (v : MLString) : ∀ i : List (H_type × H_type),
    toHand (Faithful.revAssocd (.Tyvar v) i (.Tyvar v)) =
      substVar v (i.map (Prod.map toHand toHand))
  | [] => by simp [toHand, Faithful.revAssocd, substVar]
  | (x,.Tyvar y) :: i => by
    by_cases h : v = y <;> simp [substVar, Faithful.revAssocd, h, eq_comm, toHand, lookup v i]
  | (x,.Tyapp y l) :: i => by simp [substVar, Faithful.revAssocd, toHand, lookup v i]

theorem subst_agrees (i : List (H_type × H_type)) (t : H_type) :
    toHand (h_TYPE_SUBST i t) = typeSubst (i.map (Prod.map toHand toHand)) (toHand t) := by
  induction t using Synth.type_induct with
  | var x => rw [h_TYPE_SUBST, toHand]; exact lookup x i
  | app x l ih =>
    rw [h_TYPE_SUBST, toHand, toHand, typeSubst, typeSubstListMap, List.map_map, List.map_map]
    exact congrArg (HolType.tyapp x) (List.map_congr_left ih)

end Hol2Lean.Candle.Synth.Tests
