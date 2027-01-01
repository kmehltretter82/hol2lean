import Hol2Lean.CakeML.Operations
import Hol2Lean.CakeML.Values

namespace Hol2Lean.CakeML.Environment
open Candle Candle.Faithful Store
export Lib (el hd cond zip union)

def valueLibrary : Statements.Export where
  article := include_str "../../experiments/statements/valueLibrary.art"
  names := include_str "../../experiments/statements/valueLibrary.names"
  schemes := include_str "../../experiments/statements/valueLibrary.tsv"

def cakeNamespace : Statements.Export where
  article := include_str "../../experiments/statements/cakeNamespace.art"
  names := include_str "../../experiments/statements/cakeNamespace.names"
  schemes := include_str "../../experiments/statements/cakeNamespace.tsv"

def cakeLiteral : Statements.Export where
  article := include_str "../../experiments/statements/cakeLiteral.art"
  names := include_str "../../experiments/statements/cakeLiteral.names"
  schemes := include_str "../../experiments/statements/cakeLiteral.tsv"

def cakeTypeEnv : Statements.Export where
  article := include_str "../../experiments/statements/cakeTypeEnv.art"
  names := include_str "../../experiments/statements/cakeTypeEnv.names"
  schemes := include_str "../../experiments/statements/cakeTypeEnv.tsv"

def cakeSemEnv : Statements.Export where
  article := include_str "../../experiments/statements/cakeSemEnv.art"
  names := include_str "../../experiments/statements/cakeSemEnv.names"
  schemes := include_str "../../experiments/statements/cakeSemEnv.tsv"

def environmentSets : Statements.Export where
  article := include_str "../../experiments/statements/environmentSets.art"
  names := include_str "../../experiments/statements/environmentSets.names"
  schemes := include_str "../../experiments/statements/environmentSets.tsv"

def operators := Operations.operators ++ [
  ("HOL4.namespace.id", 2, "Ident"), ("HOL4.namespace.namespace", 3, "NS"),
  ("HOL4.integer.int", 0, "Int"), ("HOL4.string.char", 0, "UInt8"),
  ("HOL4.ast.lit", 0, "Literal"), ("HOL4.semanticPrimitives.sem_env", 1, "SemEnv"),
  ("HOL4.typeSystem.tenv_val_exp", 0, "Context"), ("HOL4.typeSystem.type_env", 0, "TypeEnv")]

def fromTheory (name : String) (items : List (String × String)) :=
  items.map fun (n,v) => ("HOL4." ++ name ++ "." ++ n,v)

private def selectors (n t : String) (fields : List String) : List (String × String) :=
  let key := "recordtype\\." ++ n
  (key, t ++ ".mk") :: fields.map fun f => (key ++ "\\.seldef\\." ++ f, t ++ "." ++ f)

def vocabulary := Operations.vocabulary.map (fun (n,v) =>
    (n,if n == "HOL4.alist.ALOOKUP" then "Lib.lookup" else v)) ++ [
    ("HOL4.finite_map.FUPDATE_LIST", "fupdateList"), ("HOL4.list.LIST_REL", "listRel"),
    ("HOL4.pair.setSND", "setSnd"), ("HOL4.pred_set.IMAGE", "setImage"),
    ("HOL4.pred_set.BIGUNION", "bigUnion")] ++
  fromTheory "namespace" ([
    ("Short", "short"), ("Long", "Ident.long"), ("id_CASE", "idCase"),
    ("Bind", "CakeML.bind"), ("namespace_CASE", "nsCase"), ("namespaceSET3", "nsValues"),
    ("alist_to_ns", "fromList"), ("mk_id", "mkId"), ("id_to_n", "localName"),
    ("id_to_mods", "modules")] ++
    ["nsLookup","nsLookupMod","nsSub","nsAll2","nsAll","nsEmpty","nsBind","nsAppend",
      "nsLift","nsBindList","nsOptBind","nsSing"].map fun n => (n,n)) ++
  fromTheory "ast" [("IntLit","Literal.int"), ("Char","Literal.char"), ("StrLit","Literal.str"),
    ("Word8","Literal.word8"), ("Word64","Literal.word64"), ("Float64","Literal.float64"),
    ("lit_CASE","litCase")] ++
  fromTheory "typeSystem" (selectors "type_env" "TypeEnv" ["v","c","t"] ++ [
    ("type_env_CASE", "typeEnvCase"), ("Empty","Context.empty"), ("Bind_tvar","Context.tvar"),
    ("Bind_name","Context.name"), ("tenv_val_exp_CASE","contextCase"),
    ("num_tvs","numTvs"), ("bind_tvar","bindTvar"), ("bind_var_list","bindVars")]) ++
  fromTheory "semanticPrimitives" (selectors "sem_env" "SemEnv" ["v","c"] ++ [
    ("sem_env_CASE","semCase"), ("sem_envSET","semSet")])

def articles := [("valueLibrary", valueLibrary), ("cakeNamespace", cakeNamespace), ("cakeLiteral", cakeLiteral),
  ("cakeTypeEnv", cakeTypeEnv), ("cakeSemEnv", cakeSemEnv), ("environmentSets", environmentSets)]
def symbols := Statements.symbols (articles.map Prod.snd) operators vocabulary
def checkedTable := symbols.table `Hol2Lean.CakeML.Environment.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Environment.symbols
end Table

end Hol2Lean.CakeML.Environment
