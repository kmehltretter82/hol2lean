import Hol2Lean.Alignment
import Hol2Lean.Definitions

namespace Hol2Lean.Candle.Mappings
open Alignment

/-- Both models of the syntax must satisfy the same library obligations. -/
def syntaxRules : List Alignment.Rule := common ++ [
  .datatype ["HOL4.ternaryComparisons.LESS", "HOL4.ternaryComparisons.EQUAL",
    "HOL4.ternaryComparisons.GREATER"]
    ["ternaryComparisons_ordering_distinct", "ternaryComparisons_ordering_nchotomy"],
  .datatype ["HOL4.string.CHR", "HOL4.string.ORD"] ["string_CHR_ORD", "string_ORD_CHR"],
  .datatype ["HOL4.holSyntaxLib.Clash", "HOL4.holSyntaxLib.Result"]
    ["holSyntaxLib_result_11", "holSyntaxLib_result_distinct", "holSyntaxLib_result_induction"],
  .specification "HOL4.relation.RTC" ["relation_RTC_RULES", "relation_RTC_INDUCT"],
  .specification "HOL4.pred_set.GSPEC" ["pred_set_GSPECIFICATION"],
  .specification "HOL4.finite_map.FEMPTY" ["finite_map_FLOOKUP_EMPTY", "finite_map_fmap_INDUCT"],
  .specification "HOL4.finite_map.FUPDATE" ["finite_map_FLOOKUP_UPDATE", "finite_map_fmap_INDUCT"],
  .specification "HOL4.finite_map.FLOOKUP"
    ["finite_map_FLOOKUP_EMPTY", "finite_map_FLOOKUP_UPDATE", "finite_map_FLOOKUP_EXT"],
  .specification "HOL4.finite_map.FRANGE" ["finite_map_FRANGE_FLOOKUP"],
  .specification "HOL4.holSyntax.VARIANT_PRIMES" ["VARIANT_PRIMES_def"]] ++
  ["has_type", "RACONV", "type_lt", "term_lt", "proves", "updates"].map fun n =>
    Alignment.Rule.specification ("HOL4.holSyntax." ++ (if n == "proves" then "|-" else n))
      [n ++ "_rules", n ++ "_ind", n ++ "_cases"]

def constructors (stem : String) (names : List String) : Alignment.Rule :=
  .datatype names ([stem ++ "_11", stem ++ "_induction", stem ++ "_case_def"] ++
    (if names.length > 1 then [stem ++ "_distinct"] else []))

def handwritten : List Alignment.Rule := syntaxRules ++
  [("type", ["Tyvar", "Tyapp"]), ("term", ["Var", "Const", "Comb", "Abs"]),
   ("update", ["ConstSpec", "TypeDefn", "NewType", "NewConst", "NewAxiom"])].map
     fun (stem, cs) => constructors stem (cs.map ("HOL4.holSyntax." ++ ·))

/-- Require the actual equation from which each body was generated,
    including both heads of every mutually recursive definition. -/
def generated (p : Definitions.Plan) (rules : List Alignment.Rule) : List Alignment.Rule :=
  let special := rules.flatMap Alignment.Rule.symbols
  rules ++ (p.datatypes.map fun d =>
    constructors d.hol ((p.constructors.filter (·.2 == d.hol)).map Prod.fst)) ++
    p.defs.flatMap fun d => ((d.name :: d.partners).filter (!special.contains ·)).map
      fun n => .equation n d.fact

def inventory (p : Definitions.Plan) : Generated where
  datatypes := p.datatypes.map (·.hol)
  constants := (p.constructors.map Prod.fst) ++ p.defs.flatMap fun d => d.name :: d.partners

end Hol2Lean.Candle.Mappings
