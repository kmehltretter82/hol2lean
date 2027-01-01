import Hol2Lean.CakeML.Constructors
import Hol2Lean.CakeML.Expansion
import Hol2Lean.CakeML.Certificates

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store Environment
export Lib (cond hd el zip)

def refBindings : Statements.Export where
  article := include_str "../../experiments/statements/refBindings.art"
  names := include_str "../../experiments/statements/refBindings.names"
  schemes := include_str "../../experiments/statements/refBindings.tsv"

def refSyntax : Statements.Export where
  article := include_str "../../experiments/statements/refSyntax.art"
  names := include_str "../../experiments/statements/refSyntax.names"
  schemes := include_str "../../experiments/statements/refSyntax.tsv"

def refTyping : Statements.Export where
  article := include_str "../../experiments/statements/refTyping.art"
  names := include_str "../../experiments/statements/refTyping.names"
  schemes := include_str "../../experiments/statements/refTyping.tsv"

def refResults : Statements.Export where
  article := include_str "../../experiments/statements/refResults.art"
  names := include_str "../../experiments/statements/refResults.names"
  schemes := include_str "../../experiments/statements/refResults.tsv"

def refPrimitives : Statements.Export where
  article := include_str "../../experiments/statements/refPrimitives.art"
  names := include_str "../../experiments/statements/refPrimitives.names"
  schemes := include_str "../../experiments/statements/refPrimitives.tsv"

def refEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/refEvaluation.art"
  names := include_str "../../experiments/statements/refEvaluation.names"
  schemes := include_str "../../experiments/statements/refEvaluation.tsv"

def refConstructors : Statements.Export where
  article := include_str "../../experiments/statements/refConstructors.art"
  names := include_str "../../experiments/statements/refConstructors.names"
  schemes := include_str "../../experiments/statements/refConstructors.tsv"

def refSoundness : Statements.Export where
  article := include_str "../../experiments/statements/refSoundness.art"
  names := include_str "../../experiments/statements/refSoundness.names"
  schemes := include_str "../../experiments/statements/refSoundness.tsv"

def refArithmetic : Statements.Export where
  article := include_str "../../experiments/statements/refArithmetic.art"
  names := include_str "../../experiments/statements/refArithmetic.names"
  schemes := include_str "../../experiments/statements/refArithmetic.tsv"

def refReject : Statements.Export where
  article := include_str "../../experiments/statements/refReject.art"
  names := include_str "../../experiments/statements/refReject.names"
  schemes := include_str "../../experiments/statements/refReject.tsv"

def articles := [("refBindings",refBindings), ("refSyntax",refSyntax),
  ("refTyping",refTyping), ("refResults",refResults),
  ("refPrimitives",refPrimitives), ("refEvaluation",refEvaluation),
  ("refConstructors",refConstructors), ("refSoundness",refSoundness),
  ("refArithmetic",refArithmetic), ("refReject",refReject)]

def operators := Environment.operators ++ [
  ("HOL4.ast.exp",0,"Ref.Expr"), ("HOL4.ast.op",0,"Op"),
  ("HOL4.semanticPrimitives.v",0,"Val"),
  ("HOL4.typeSoundInvariants.store_t",0,"CellType"),
  ("HOL4.ffi.ffi_state",1,"Foreign"), ("HOL4.ffi.final_event",0,"FinalEvent"),
  ("HOL4.semanticPrimitives.abort",0,"Abort"), ("HOL4.semanticPrimitives.error_result",1,"Err"),
  ("HOL4.semanticPrimitives.result",2,"Result"), ("HOL4.semanticPrimitives.state",1,"State")]

def vocabulary :=
  (Source.vocabulary.map fun (n,v) => (n,match n with
    | "HOL4.typeSystem.type_e" => "Typed"
    | _ => (v.replace "model.Expr" "Ref.Expr").replace "model" "staticModel")) ++
  fromTheory "ast" [("Opref","Op.alloc"), ("Opderef","Op.read"), ("Opassign","Op.write"),
    ("Lit","Ref.Expr.lit"), ("Ident","Ref.Expr.var"), ("Fun","Ref.Expr.fn"),
    ("Let","Ref.Expr.letE"), ("App","Ref.Expr.app")] ++
  fromTheory "typeSystem" [("type_op","typeOp"), ("type_es","TypedList"),
    ("deBruijn_inc","shift"), ("deBruijn_subst","Ref.instantiate"), ("opt_bind_name","optBind"),
    ("tveLookup","localLookup"), ("lookup_varE","lookupE"), ("lookup_var","lookupVar")] ++
  fromTheory "semanticPrimitives" ([
    ("abort_CASE","abortCase"), ("error_result_CASE","errCase"), ("result_CASE","resultCase"),
    ("Rval","Result.val"), ("Rerr","failure"), ("Rraise","Err.raise"), ("Rabort","Err.abort"),
    ("Rtype_error","Abort.typeError"), ("Rtimeout_error","Abort.timeout"), ("Rffi_error","Abort.ffi"),
    ("bind_stamp","Stamp.exnStamp 0"), ("chr_stamp","Stamp.exnStamp 1"),
    ("div_stamp","Stamp.exnStamp 2"), ("subscript_stamp","Stamp.exnStamp 3"),
    ("bool_type_num","Nat.zero"), ("list_type_num","Nat.succ Nat.zero"), ("do_app","doApp"),
    ("recordtype\\.sem_env\\.seldef\\.v_fupd","setVars")] ++
    [("refs","State.refs"), ("ffi","State.ffi"), ("clock","State.clock"),
     ("refs_fupd","setRefs"), ("ffi_fupd","setFfi"), ("next_type_stamp","State.nextType"),
     ("next_exn_stamp","State.nextExn")].map fun (f,v) => ("recordtype\\.state\\.seldef\\." ++ f,v)) ++
  fromTheory "typeSoundInvariants" [("ctMap_has_exns","hasExceptions"), ("ctMap_has_lists","hasLists"),
    ("ctMap_has_bools","hasBooleans"), ("good_ctMap","good")] ++
  fromTheory "evaluate" [("evaluate","Ref.evaluate"), ("list_result","listResult")]

def symbols := Statements.symbols (articles.map Prod.snd) operators vocabulary
def checkedTable := Article.symbols.table `Hol2Lean.CakeML.Ref.Article.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Article.symbols
end Table

end Hol2Lean.CakeML.Ref.Article
