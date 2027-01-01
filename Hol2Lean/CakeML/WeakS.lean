import Hol2Lean.CakeML.Store

/- The reuse test. The article can only use symbols and type schemes already
   present in Store. It supplies no equations for the interpretation. -/
namespace Hol2Lean.CakeML.Store
open Lean Candle Candle.Faithful

def heldOut : Statements.Export where
  article := include_str "../../experiments/statements/storeWeakS.art"
  names := include_str "../../experiments/statements/storeWeakS.names"
  schemes := include_str "../../experiments/statements/storeWeakS.tsv"

private def mappings : Elab.Command.CommandElabM Json := do
  let .defnInfo d ← getConstInfo `Hol2Lean.CakeML.Store.Table.coverage
    | throwError "expected store audit"
  let .lit (.strVal s) := d.value | throwError "expected a JSON report"
  ofExcept (Json.parse s >>= (·.getObjVal? "mappings"))

set_option linter.all false in
set_option Elab.async false in
run_cmd do
  -- Require a complete audit before the third theorem even exists.
  let saved ← get
  audit []
  let frozen ← mappings
  set saved
  for line in heldOut.schemes.splitOn "\n" do
    unless line.isEmpty || (symbols.schemes.splitOn "\n").contains line do
      throwError "new or changed signature in storeWeakS: {line}"
  Statements.proveAll heldOut (← ofExcept checkedTable) [
    ("store_type_extension_weakS", "rintro old new ⟨extra, rfl, fresh⟩ k v hv
  simpa only [lookupUnion, (fresh k).resolve_right (by simp [hv]), optionCase] using hv")]

  audit [⟨"storeWeakS", heldOut, `Hol2Lean.CakeML.Store, []⟩]
  unless (← mappings) == frozen do
    throwError "storeWeakS changed the mappings or their supporting laws"

end Hol2Lean.CakeML.Store
