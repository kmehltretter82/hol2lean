import Hol2Lean.CakeML.EnvironmentProof
import Hol2Lean.CakeML.TypingProof
import Hol2Lean.CakeML.Sound

namespace Hol2Lean.CakeML.Source.Facts
open Candle Candle.Faithful

private def requirements : List Alignment.Rule := [
  Mappings.constructors "store_t"
    (["Ref_t","Varray_t","W8array_t"].map ("HOL4.typeSoundInvariants." ++ ·)),
  Mappings.constructors "v"
    (["Litv","Conv","Closure","Recclosure","Loc","Vectorv","Env"].map ("HOL4.semanticPrimitives." ++ ·)),
  .specification "HOL4.typeSoundInvariants.type_v" ["type_v_rules","type_v_ind","type_v_cases"],
  .parameter "HOL4.typeSystem.type_e" "Arbitrary expression typing judgment supplied by Static.typeE",
  .parameter "HOL4.typeSystem.type_funs" "Arbitrary function typing judgment supplied by Static.typeFuns"]

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept Source.checkedTable)
    (Source.articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Source.Facts,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable, ← ofExcept Operations.checkedTable,
      ← ofExcept Environment.checkedTable]

end Hol2Lean.CakeML.Source.Facts

/- This is the single source theorem that needs the two additional laws.
   Its interpretation of type_v is checked against the one above. -/
namespace Hol2Lean.CakeML.Weakening
open Candle Candle.Faithful Store

def valueWeakening : Statements.Export where
  article := include_str "../../experiments/statements/valueWeakening.art"
  names := include_str "../../experiments/statements/valueWeakening.names"
  schemes := include_str "../../experiments/statements/valueWeakening.tsv"

def symbols : Statements.Symbols :=
  {Statements.symbols [valueWeakening] Source.operators
    (("HOL4.typeSoundInvariants.type_v","typeV model.toStatic") ::
      Source.vocabulary.filter (·.1 != "HOL4.typeSoundInvariants.type_v")) with
    model := some ``WithWeakening}

def checkedTable := Weakening.symbols.table `Hol2Lean.CakeML.Weakening.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Weakening.symbols
end Table

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  Statements.proveAll valueWeakening T [("type_v_weakening","rintro n c s v t h m d f ⟨nm,cd,sf⟩
  apply weakenValue h _ cd sf
  exact nm.elim (fun z => .inr ⟨z,model.expansion⟩) Or.inl")]
  Alignment.audit T [⟨"valueWeakening",valueWeakening,`Hol2Lean.CakeML.Weakening,[]⟩] []
    [← ofExcept Source.checkedTable] (project := ``WithWeakening.toStatic)

end Hol2Lean.CakeML.Weakening
