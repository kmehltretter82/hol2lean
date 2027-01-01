import Tests.Statements
import Tests.CandleDefinitions
import Tests.CandleMonadic

/- Run directly with Leap to assemble the cached audits. Check the partition
   of facts independently against the name files on disk. -/
namespace Hol2Lean.StatementCoverage
open Lean Elab Command

def models : List (String × Name) := [
  ("parmove", ``Parmove.Inputs.Library.Table.coverage),
  ("holSyntaxHandwritten", ``Candle.Faithful.Table.coverage),
  ("holSyntax", ``Candle.Synth.Table.coverage),
  ("holKernelLibrary", ``Candle.Monadic.Library.coverage),
  ("holKernel", ``Candle.Monadic.Table.coverage),
  ("holKernelProof", ``Candle.Monadic.Proof.Table.coverage)]

private def fields (j : Json) (key : String) : IO (List (String × Json)) := do
  let obj ← IO.ofExcept (j.getObjVal? key >>= Json.getObj?)
  return obj.toList

def check (key : String) (model : Json) (tables : List (String × Json)) : IO Unit := do
  let articles ← IO.ofExcept (model.getObjValAs? (List Json) "articles")
  let mut proved := []
  let mut pending := 0
  for a in articles do
    let label ← IO.ofExcept (a.getObjValAs? String "article")
    let names := (← IO.FS.readFile s!"experiments/statements/{label}.names").splitOn "\n"
    let laws := (← fields a "axiomsByFact").map Prod.fst
    let outstanding ← IO.ofExcept (a.getObjValAs? (List String) "outstanding")
    let excluded ← IO.ofExcept (a.getObjValAs? (List String) "excluded")
    let all := laws ++ outstanding ++ excluded
    unless (names.filter (!·.isEmpty)).mergeSort == all.mergeSort &&
        (← IO.ofExcept (a.getObjValAs? Nat "exported")) == all.length &&
        (← IO.ofExcept (a.getObjValAs? Nat "proved")) == laws.length do
      throw <| IO.userError s!"incomplete coverage of {label}"
    pending := pending + outstanding.length
    proved := laws ++ proved
  let mappings ← fields model "mappings"
  let generated ← IO.ofExcept (model.getObjVal? "generated" >>= (·.getObjValAs? (List String) "constants"))
  unless generated.Nodup && generated.all (fun n => (mappings.lookup n).isSome) do
    throw <| IO.userError s!"invalid generated inventory for {key}"
  for (n,m) in mappings do
    let laws ← IO.ofExcept (m.getObjValAs? (List String) "laws")
    unless laws.all proved.contains do throw <| IO.userError s!"missing proof for {n}"
    for p in ← IO.ofExcept (m.getObjValAs? (List String) "providers") do
      let some provider := tables.lookup p | throw <| IO.userError s!"unknown provider {p}"
      discard <| IO.ofExcept (provider.getObjVal? "mappings" >>= (·.getObjVal? n))
  IO.println s!"{key}: {generated.length} generated constants, {mappings.length} mappings, {proved.length} proofs, {pending} open"

run_cmd do
  let reports ← models.mapM fun (key,n) => do
    let .defnInfo d ← getConstInfo n | throwError "expected audit {n}"
    let .lit (.strVal s) := d.value | throwError "expected JSON for {n}"
    pure (key, ← ofExcept (Json.parse s))
  let tables ← reports.mapM fun (_,m) => do pure (← IO.ofExcept (m.getObjValAs? String "table"), m)
  for (key,m) in reports do check key m tables
  let result := Json.mkObj [("version", toJson 1), ("models", Json.mkObj reports)]
  IO.FS.createDirAll ".replay"
  IO.FS.writeFile ".replay/statements.json" (result.pretty ++ "\n")

end Hol2Lean.StatementCoverage
