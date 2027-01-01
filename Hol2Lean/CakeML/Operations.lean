import Hol2Lean.CakeML.Memory

namespace Hol2Lean.CakeML.Operations
open Candle Candle.Faithful CakeML.Store
export Lib (el hd cond)

def storeOpsLibrary : Statements.Export where
  article := include_str "../../experiments/statements/storeOpsLibrary.art"
  names := include_str "../../experiments/statements/storeOpsLibrary.names"
  schemes := include_str "../../experiments/statements/storeOpsLibrary.tsv"

def thunkMode : Statements.Export where
  article := include_str "../../experiments/statements/thunkMode.art"
  names := include_str "../../experiments/statements/thunkMode.names"
  schemes := include_str "../../experiments/statements/thunkMode.tsv"

def storeOps : Statements.Export where
  article := include_str "../../experiments/statements/storeOps.art"
  names := include_str "../../experiments/statements/storeOps.names"
  schemes := include_str "../../experiments/statements/storeOps.tsv"

def storeTypes : Statements.Export where
  article := include_str "../../experiments/statements/storeTypes.art"
  names := include_str "../../experiments/statements/storeTypes.names"
  schemes := include_str "../../experiments/statements/storeTypes.tsv"

def typeNames := ["Tarray", "Tbool", "Tchar", "Texn", "Tfn", "Tint", "Tlist", "Tref",
  "Tstring", "Ttup", "Tvector", "Tword64", "Tword8", "Tword8array", "Tdouble"]

def operators := Lib.operators ++ [
  ("HOL4.finite_map.fmap", 2, "FMap"), ("HOL4.mlstring.mlstring", 0, "MLString"),
  ("HOL4.one.one", 0, "Unit"), ("HOL4.fcp.bit0", 1, "Twice"), ("HOL4.fcp.cart", 2, "Cart"),
  ("HOL4.ast.thunk_mode", 0, "ThunkMode"), ("HOL4.semanticPrimitives.store_v", 1, "Cell"),
  ("HOL4.semanticPrimitives.stamp", 0, "Stamp"), ("HOL4.typeSystem.t", 0, "CakeML.Ty")]

def vocabulary := Candle.Faithful.symbols ++ [
  ("HOL4.list.LUPDATE", "lupdate"), ("HOL4.finite_map.FEVERY", "fevery"),
  ("HOL4.ast.Evaluated", "ThunkMode.evaluated"), ("HOL4.ast.NotEvaluated", "ThunkMode.pending"),
  ("HOL4.ast.thunk_mode_CASE", "thunkCase")] ++
  [("TypeStamp", "Stamp.typeStamp"), ("ExnStamp", "Stamp.exnStamp"),
   ("stamp_CASE", "stampCase"), ("same_type", "sameType"),
   ("Refv", "Cell.ref"), ("W8array", "Cell.bytes"), ("Varray", "Cell.array"),
   ("Thunk", "Cell.thunk"), ("store_v_CASE", "cellCase"), ("store_v_same_type", "sameKind"),
   ("empty_store", "emptyStore"), ("store_lookup", "CakeML.lookup"),
   ("store_assign", "assign"), ("store_alloc", "alloc")].map
     (fun (n,v) => ("HOL4.semanticPrimitives." ++ n,v)) ++
  ([("Tvar", "CakeML.Ty.var"), ("Tvar_db", "CakeML.Ty.db"), ("Tapp", "CakeML.Ty.app"),
    ("t_CASE", "tyCase"), ("check_freevars", "checkFree"), ("type_subst", "substType"),
    ("prim_type_nums", "primitiveTypes")] ++
    typeNames.flatMap fun n => [(n,n), (n ++ "_num", n ++ "_num")]).map
      (fun (n,v) => ("HOL4.typeSystem." ++ n,v))

def symbols := Statements.symbols [storeOpsLibrary, thunkMode, storeOps, storeTypes] operators vocabulary
def checkedTable := symbols.table `Hol2Lean.CakeML.Operations.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Operations.symbols
end Table

private def compute := "repeat' first | rfl | apply And.intro | intro"

def datatypes : List Datatype := [
  ⟨"thunk_mode", "ThunkMode", "thunkCase", 2⟩,
  ⟨"store_v", "Cell", "cellCase", 4⟩,
  ⟨"stamp", "Stamp", "stampCase", 2⟩,
  ⟨"t", "CakeML.Ty", "tyCase", 3⟩]

private def proofs : List (String × String) := [
  ("list_HD", compute), ("list_TL_DEF", compute), ("list_EL", compute),
  ("list_LUPDATE_def", "simp [All, lupdate]"), ("list_MEM", "simp [All, holds, listSet]"),
  ("finite_map_FEVERY_ALL_FLOOKUP", compute),
  ("store_v_same_type_def", "intro a b
  cases a <;> (try cases ‹ThunkMode›) <;> cases b <;> rfl"),
  ("empty_store_def", "rfl"), ("store_lookup_def", "exact lookupEq"),
  ("store_assign_def", "exact assignEq"), ("store_alloc_def", compute),
  ("same_type_def", compute), ("t_induction", "exact fun P h => tyInduct h.1 h.2.1 h.2.2"),
  ("check_freevars_def", "simp [All, checkFree, every, holds, listSet]"),
  ("type_subst_def", "simp [All, substType] <;> exact fun _ _ => rfl"), ("prim_type_nums_def", "rfl")] ++
  (typeNames.flatMap fun n => [(n ++ "_num_def", "rfl"), (n ++ "_def", compute)]) ++
  datatypes.flatMap Datatype.proofs

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  for x in [storeOpsLibrary, thunkMode, storeOps, storeTypes] do
    Statements.proveAll x T proofs

private def requirements : List Alignment.Rule := [
  .datatype ["HOL4.ast.Evaluated", "HOL4.ast.NotEvaluated"]
    ["thunk_mode_distinct", "thunk_mode_induction", "thunk_mode_case_def"],
  .specification "HOL4.list.HD" ["list_HD"],
  .specification "HOL4.list.EL" ["list_EL"],
  .specification "HOL4.finite_map.FEVERY" ["finite_map_FEVERY_ALL_FLOOKUP"],
  Mappings.constructors "store_v" (["Refv","W8array","Varray","Thunk"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "stamp" (["TypeStamp","ExnStamp"].map ("HOL4.semanticPrimitives." ++ ·)),
  Mappings.constructors "t" (["Tvar","Tvar_db","Tapp"].map ("HOL4.typeSystem." ++ ·))]

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  let articles := [("storeOpsLibrary", storeOpsLibrary), ("thunkMode", thunkMode),
    ("storeOps", storeOps), ("storeTypes", storeTypes)]
  Alignment.audit (← ofExcept checkedTable)
    (articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Operations,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable]

end Hol2Lean.CakeML.Operations
