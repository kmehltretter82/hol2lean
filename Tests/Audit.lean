import Tests.Consumer

open Lean

private partial def dependencies (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : Except String NameSet := do
  let n :: rest := todo | return seen
  if seen.contains n then return ← dependencies env rest seen
  let some info := env.find? n | throw s!"missing dependency {n}"
  dependencies env (info.getUsedConstantsAsSet.toList ++ rest) (seen.insert n)

private def audit (n : Name) (count : Nat) : CoreM Unit := do
  let allowed := [``propext, ``Quot.sound]
  let axioms ← collectAxioms n
  for a in axioms do
    unless allowed.contains a do throwError "disallowed axiom {a} in {n}"
  let env := (← getEnv).setExporting false
  let deps ← ofExcept (dependencies env [n])
  let mut steps := 0
  if n == ``Hol2Lean.REVERSE_APPEND then
    for d in [``Hol2Lean.Replay.appendNil, ``Hol2Lean.Replay.appendAssoc,
              ``Hol2Lean.Imports.accumulator, ``Hol2Lean.Imports.i9] do
      unless deps.contains d do throwError "missing reverse dependency {d}"
  for d in deps do
    if let .str ns id := d then
      if ns == `Hol2Lean.Replay && id.startsWith "n" && (id.drop 1).toString.toNat?.isSome then
        steps := steps+1
    if let some (.thmInfo _) := env.find? d then
      if (`List).isPrefixOf d then throwError "library list theorem {d} in {n}"
  unless steps == count do throwError "{n}: expected {count} steps, found {steps}"
  logInfo m!"{n} uses {steps} steps and axioms {axioms}"

run_cmd do
  for (n,k) in [(``Hol2Lean.APPEND_NIL,355), (``Hol2Lean.APPEND_ASSOC,402),
                (``Hol2Lean.REVERSE_APPEND,651), (``consumer,651)] do
    Lean.Elab.Command.liftCoreM (audit n k)

#print axioms Hol2Lean.execute_sound
#print axioms Hol2Lean.sound
