import Hol2Lean.Candle.Semantics.Sessions
import Hol2Lean.Candle.Semantics.Tuples

/- HOL4's vocabulary for the semantics, interpreted by the definitions in this
   directory. The next file checks HOL4's statements about them. -/
namespace Hol2Lean.Candle.Semantics
open Lean Faithful Standard Lib
open Synth (H_type H_term H_update)
export Lib (cond optionCase lookup)
/-- A predicate holds on all bindings of a finite map. -/
def fevery (p : α × β → Prop) (m : FMap α β) := ∀ a b, m.val a b → p (a,b)

def existsUnique (p : α → Prop) := Exists p ∧ ∀ x y, p x ∧ p y → x = y

def setSpec : Statements.Export where
  article := include_str "../../../experiments/statements/setSpec.art"
  names := include_str "../../../experiments/statements/setSpec.names"
  schemes := include_str "../../../experiments/statements/setSpec.tsv"

def holSemantics : Statements.Export where
  article := include_str "../../../experiments/statements/holSemantics.art"
  names := include_str "../../../experiments/statements/holSemantics.names"
  schemes := include_str "../../../experiments/statements/holSemantics.tsv"

def soundness : Statements.Export where
  article := include_str "../../../experiments/statements/holSoundness.art"
  names := include_str "../../../experiments/statements/holSoundness.names"
  schemes := include_str "../../../experiments/statements/holSoundness.tsv"

def models : Statements.Export where
  article := include_str "../../../experiments/statements/holSemanticsModels.art"
  names := include_str "../../../experiments/statements/holSemanticsModels.names"
  schemes := include_str "../../../experiments/statements/holSemanticsModels.tsv"

def extension : Statements.Export where
  article := include_str "../../../experiments/statements/holExtension.art"
  names := include_str "../../../experiments/statements/holExtension.names"
  schemes := include_str "../../../experiments/statements/holExtension.tsv"

def consistency : Statements.Export where
  article := include_str "../../../experiments/statements/holConsistency.art"
  names := include_str "../../../experiments/statements/holConsistency.names"
  schemes := include_str "../../../experiments/statements/holConsistency.tsv"

def library : Statements.Export where
  article := include_str "../../../experiments/statements/holSemanticsLibrary.art"
  names := include_str "../../../experiments/statements/holSemanticsLibrary.names"
  schemes := include_str "../../../experiments/statements/holSemanticsLibrary.tsv"

def vocabulary : List (String × String) :=
  let here (thy : String) (l : List (String × String)) : List (String × String) :=
    l.map fun (n,v) => (s!"HOL4.{thy}.{n}","Semantics." ++ v)
  here "setSpec" [
    ("extensional","extensional"), ("is_separation","isSeparation"), ("is_power","isPower"),
    ("is_union","isUnion"), ("is_upair","isUpair"), ("is_set_theory","IsSetTheory"),
    ("sub","separate!"), ("power","power!"), ("union","unions!"), ("upair","upair!"), ("empty","emptySet!"),
    ("unit","unit!"), ("one","one!"), ("two","two!"), ("pair","pairSet!"), ("binary_union","binaryUnion!"),
    ("product","product!"), ("relspace","relspace!"), ("funspace","funspace!"), ("apply","apply!"),
    ("true","trueSet!"), ("false","falseSet!"), ("boolean","boolean!"), ("holds","holdsAt!"),
    ("abstract","abstract!"), ("is_choice","isChoice"), ("is_infinite","isInfinite"),
    ("is_model","IsModel"), ("tuple0","tuple!"), ("bigcross0","bigcross!")] ++
  here "holSemantics" [
    ("is_type_assignment0","IsTypeAssignment"), ("is_type_valuation0","IsTypeValuation"),
    ("typesem","typesem"), ("is_term_assignment0","IsTermAssignment"),
    ("is_term_valuation0","IsTermValuation"), ("is_valuation0","IsValuation"),
    ("instance","instanceOf!"), ("termsem0","termsem!"), ("satisfies0","Satisfies!"),
    ("is_interpretation0","IsInterpretation"), ("is_std_type_assignment0","IsStdTypes!"),
    ("interprets0","Interprets"), ("is_std_interpretation0","IsStdInterpretation!"),
    ("models0","Models!"), ("entails0","Entails!"), ("is_structure0","IsStructure!")] ++
  here "holSemanticsExtra" [("equal_on","EqualOn")] ++
  here "holExtension" [("sound_update0","SoundUpdate!")] ++
  here "holConsistency" [("consistent_theory","Consistent")] ++
  here "finite_map" [("FEVERY","fevery")] ++ here "bool" [("?!","existsUnique")]

def symbols : Check Statements.Symbols := do
  let s := (← Monadic.Proof.plan).symbols
  let known := s.constants.map fun (n,v) => if n == "HOL4.list.LIST_REL" then (n,"Monadic.Proof.listRel") else (n,v)
  return Statements.symbols [setSpec,holSemantics,soundness,models,extension,consistency,library]
    (s.operators.filter fun (n,_) => !n.startsWith "HOL4.holKernel" && !n.startsWith "HOL4.ml_monadBase")
    ((known.filter fun (n,_) => !n.startsWith "HOL4.holKernel") ++ vocabulary)

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable (← ofExcept symbols)
end Table

end Hol2Lean.Candle.Semantics
