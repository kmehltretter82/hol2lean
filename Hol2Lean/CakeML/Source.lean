import Hol2Lean.CakeML.Environment
import Hol2Lean.CakeML.ValueTyping

namespace Hol2Lean.CakeML.Source
open Candle Candle.Faithful Store Environment
export Lib (cond zip)

def cakeValue : Statements.Export where
  article := include_str "../../experiments/statements/cakeValue.art"
  names := include_str "../../experiments/statements/cakeValue.names"
  schemes := include_str "../../experiments/statements/cakeValue.tsv"

def cakeValueTyping : Statements.Export where
  article := include_str "../../experiments/statements/cakeValueTyping.art"
  names := include_str "../../experiments/statements/cakeValueTyping.names"
  schemes := include_str "../../experiments/statements/cakeValueTyping.tsv"

def storeInvariants : Statements.Export where
  article := include_str "../../experiments/statements/storeInvariants.art"
  names := include_str "../../experiments/statements/storeInvariants.names"
  schemes := include_str "../../experiments/statements/storeInvariants.tsv"

def storeWeakening : Statements.Export where
  article := include_str "../../experiments/statements/storeWeakening.art"
  names := include_str "../../experiments/statements/storeWeakening.names"
  schemes := include_str "../../experiments/statements/storeWeakening.tsv"

def storeSound : Statements.Export where
  article := include_str "../../experiments/statements/storeSound.art"
  names := include_str "../../experiments/statements/storeSound.names"
  schemes := include_str "../../experiments/statements/storeSound.tsv"

def operators := Environment.operators ++ [
  ("HOL4.ast.exp", 0, "model.Expr"),
  ("HOL4.semanticPrimitives.v", 0, "(Value model.Expr)"),
  ("HOL4.typeSoundInvariants.store_t", 0, "CellType")]

def vocabulary := Environment.vocabulary ++ [
  ("HOL4.finite_map.FUNION", "funion"), ("HOL4.finite_map.SUBMAP", "submap"),
  ("HOL4.weakening.weakS", "weakS"), ("HOL4.weakening.weakCT", "weakCT"),
  ("HOL4.typeSound.store_type_extension", "storeTypeExtension"),
  ("HOL4.typeSystem.type_e", "Static.typeE model"),
  ("HOL4.typeSystem.type_funs", "Static.typeFuns model")] ++
  fromTheory "semanticPrimitives" [
    ("Litv", "Value.lit model.Expr"), ("Conv", "Value.con model.Expr"),
    ("Closure", "Value.closure model.Expr"), ("Recclosure", "Value.recclosure model.Expr"),
    ("Loc", "Value.loc model.Expr"), ("Vectorv", "Value.vector model.Expr"),
    ("Env", "Value.env model.Expr"), ("v_CASE", "valueCase model.Expr")] ++
  fromTheory "typeSoundInvariants" [
    ("Ref_t","CellType.ref"), ("Varray_t","CellType.array"), ("W8array_t","CellType.bytes"),
    ("store_t_CASE","cellTypeCase"), ("ctMap_ok","ctOK"),
    ("type_sv","typeCell (Value model.Expr) (typeV model)"),
    ("type_s","typeStore (Value model.Expr) (typeV model)"),
    ("type_v","typeV model"), ("type_all_env","CakeML.typeEnv model.Expr (typeV model)"),
    ("tenv_abbrev_ok","okAbbrev"), ("tenv_ctor_ok","okCtors"), ("tenv_val_ok","okVals"),
    ("tenv_ok","okEnv"), ("tenv_val_exp_ok","okContext"), ("type_ctor","typeCtor"),
    ("add_tenvE","addContext")]

def articles := [("cakeValue", cakeValue), ("cakeValueTyping", cakeValueTyping),
  ("storeInvariants", storeInvariants), ("storeWeakening", storeWeakening), ("storeSound", storeSound)]

def symbols : Statements.Symbols :=
  {Statements.symbols (articles.map Prod.snd) operators vocabulary with model := some ``Static}

def checkedTable := Source.symbols.table `Hol2Lean.CakeML.Source.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Source.symbols
end Table

end Hol2Lean.CakeML.Source
