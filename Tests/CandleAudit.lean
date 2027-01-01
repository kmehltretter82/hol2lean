import Tests.Candle

namespace Hol2Lean.Candle.AuditTest
open Lean

private def nodeName (line : Nat) := Name.str `Hol2Lean.Candle.Replay s!"n{line}"

private partial def reachable (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : Check NameSet := do
  let n :: rest := todo | return seen
  if seen.contains n then return ← reachable env rest seen
  let some info := env.find? n | throw s!"missing declaration {n}"
  reachable env (info.getUsedConstantsAsSet.toList ++ rest) (seen.insert n)

private def usesPremise (info : ConstantInfo) : Check Bool := do
  let .thmInfo t := info | throw "expected a theorem"
  let .lam _ _ (.lam _ _ body _) _ := t.value | throw s!"missing shared binders in {t.name}"
  return body.hasLooseBVar 0

private def inspectProof (m : Machine) (e : Export) (required : Array Export) : CoreM Json := do
  let env := (← getEnv).setExporting false
  let consumerProof ← ofExcept (reachable env [``Example.consumer])
  unless consumerProof.contains ``REFL_thm && consumerProof.contains ``Example.valid &&
      consumerProof.contains ``Example.argumentOk do
    throwError "consumer must use the replay and its concrete example"
  let replay ← ofExcept (reachable env [``REFL_thm])
  let independent ← ofExcept (reachable env [``REFL_thm_choiceFree])
  for n in [``preservesStandard, ``Standard.updatesTheoryOk, ``Standard.provesTyped,
            ``Replay.reflThm, nodeName e.proof.line, ``Inputs.provesRules,
            ``Inputs.safeMkEqOk, ``Inputs.termTypeOk, ``initTheoryOk] do
    unless replay.contains n do throwError "expected dependency {n}"
  for n in [``REFL_thm_choiceFree, ``derivesREFL, ``REFL_result] do
    if consumerProof.contains n then throwError "unexpected direct proof {n}"
    unless independent.contains n do throwError "direct proof missing {n}"
  let mut nodes := #[]
  let mut classical : Std.HashSet Nat := {}
  let mut external := #[]
  let mut premises := #[]
  for n in m.nodes do
    let name := nodeName n.line
    unless replay.contains name do throwError "replay skipped {name}"
    if independent.contains name then throwError "direct proof used {name}"
    let some info := env.find? name | throwError "missing step {name}"
    let parents := n.rule.parents.map Fact.line
    let refs := info.getUsedConstantsAsSet
    for p in parents do
      unless refs.contains (nodeName p) do throwError "{name} missing parent {p}"
    for d in refs do
      if let .str ns id := d then
        if ns == `Hol2Lean.Candle.Replay && id.startsWith "n" then
          unless (id.drop 1).toString.toNat?.any parents.contains do
            throwError "{name} uses unexpected step {d}"
    let allow := Source.choiceInputs.contains n.line || parents.any classical.contains
    let axioms ← Audit.axioms name allow
    let choice := axioms.contains ``Classical.choice
    unless choice == allow do throwError "choice dependency mismatch at {name}"
    if choice then classical := classical.insert n.line
    let attrs := [("line",toJson n.line), ("axioms",toJson (axioms.map Name.toString)),
      ("choice",toJson choice)]
    if let .external s := n.rule then
      let some index := required.findIdx? (fun out => s.same out.proof.seq)
        | throwError "Candle input absent from reference requirements at {n.line}"
      let premise ← ofExcept (usesPremise info)
      if premise then premises := premises.push n.line
      external := external.push (Json.mkObj (attrs ++ [
        ("reference",toJson (index+1)), ("proof",toJson (Source.inputs.lookup n.line)),
        ("preservesTheory",toJson premise)]))
    nodes := nodes.push (Json.mkObj (attrs ++ [("rule",toJson n.command), ("parents",toJson parents)]))
  unless premises == #[33209,43320,67298] do throwError "unexpected extension premises {premises}"
  let result ← Audit.axioms ``REFL_thm true
  let direct ← Audit.axioms ``REFL_thm_choiceFree
  let consumer ← Audit.axioms ``Example.consumer true
  let extension ← Audit.axioms ``preservesStandard
  let execution ← Audit.axioms ``REFL_result
  return Json.mkObj [
    ("theorem",toJson "Hol2Lean.Candle.REFL_thm"), ("tokens",toJson m.tokens),
    ("export",toJson e.line), ("proof",toJson e.proof.line), ("steps",toJson nodes.size),
    ("choiceSteps",toJson classical.size), ("axioms",toJson (result.map Name.toString)),
    ("direct",toJson (direct.map Name.toString)), ("consumer",toJson (consumer.map Name.toString)),
    ("extension",toJson (extension.map Name.toString)), ("execution",toJson (execution.map Name.toString)),
    ("imports",.arr external), ("nodes",.arr nodes)]

set_option maxHeartbeats 0 in
run_cmd do
  let bytes ← IO.FS.readBinFile "experiments/candle/candleRefl.art"
  unless bytes == Source.article.toUTF8 do throwError "article bytes changed since compilation"
  let schemes ← IO.FS.readFile "experiments/candle/candleRefl.tsv"
  unless schemes == Source.schemes do throwError "Candle signature changed since compilation"
  let a ← ofExcept (Source.read bytes)
  let obligations ← IO.FS.readFile "experiments/candle/required.art"
  let ref ← ofExcept (readArticle ("6\nversion\n" ++ obligations) [] a.interp.vocabulary)
  unless ref.exports.size == 52 do throwError "unexpected reference inventory"
  let report ← Lean.Elab.Command.liftCoreM (inspectProof a.checked.machine a.target.entry ref.exports)
  IO.FS.createDirAll ".replay"
  IO.FS.writeFile ".replay/candle.json" report.compress

end Hol2Lean.Candle.AuditTest
