import Hol2Lean.CakeML.Constructors
import Hol2Lean.CakeML.Expansion
import Hol2Lean.CakeML.Certificates

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store Environment
export Lib (cond hd el zip null isSome)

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

def callSyntax : Statements.Export where
  article := include_str "../../experiments/statements/callSyntax.art"
  names := include_str "../../experiments/statements/callSyntax.names"
  schemes := include_str "../../experiments/statements/callSyntax.tsv"

def callRuntime : Statements.Export where
  article := include_str "../../experiments/statements/callRuntime.art"
  names := include_str "../../experiments/statements/callRuntime.names"
  schemes := include_str "../../experiments/statements/callRuntime.tsv"

def callEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/callEvaluation.art"
  names := include_str "../../experiments/statements/callEvaluation.names"
  schemes := include_str "../../experiments/statements/callEvaluation.tsv"

def callSoundness : Statements.Export where
  article := include_str "../../experiments/statements/callSoundness.art"
  names := include_str "../../experiments/statements/callSoundness.names"
  schemes := include_str "../../experiments/statements/callSoundness.tsv"

def dataSyntax : Statements.Export where
  article := include_str "../../experiments/statements/dataSyntax.art"
  names := include_str "../../experiments/statements/dataSyntax.names"
  schemes := include_str "../../experiments/statements/dataSyntax.tsv"

def dataTyping : Statements.Export where
  article := include_str "../../experiments/statements/dataTyping.art"
  names := include_str "../../experiments/statements/dataTyping.names"
  schemes := include_str "../../experiments/statements/dataTyping.tsv"

def dataRuntime : Statements.Export where
  article := include_str "../../experiments/statements/dataRuntime.art"
  names := include_str "../../experiments/statements/dataRuntime.names"
  schemes := include_str "../../experiments/statements/dataRuntime.tsv"

def dataEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/dataEvaluation.art"
  names := include_str "../../experiments/statements/dataEvaluation.names"
  schemes := include_str "../../experiments/statements/dataEvaluation.tsv"

def matchLibrary : Statements.Export where
  article := include_str "../../experiments/statements/matchLibrary.art"
  names := include_str "../../experiments/statements/matchLibrary.names"
  schemes := include_str "../../experiments/statements/matchLibrary.tsv"

def matchPatterns : Statements.Export where
  article := include_str "../../experiments/statements/matchPatterns.art"
  names := include_str "../../experiments/statements/matchPatterns.names"
  schemes := include_str "../../experiments/statements/matchPatterns.tsv"

def matchSyntax : Statements.Export where
  article := include_str "../../experiments/statements/matchSyntax.art"
  names := include_str "../../experiments/statements/matchSyntax.names"
  schemes := include_str "../../experiments/statements/matchSyntax.tsv"

def matchPatternTyping : Statements.Export where
  article := include_str "../../experiments/statements/matchPatternTyping.art"
  names := include_str "../../experiments/statements/matchPatternTyping.names"
  schemes := include_str "../../experiments/statements/matchPatternTyping.tsv"

def matchTyping : Statements.Export where
  article := include_str "../../experiments/statements/matchTyping.art"
  names := include_str "../../experiments/statements/matchTyping.names"
  schemes := include_str "../../experiments/statements/matchTyping.tsv"

def matchRuntime : Statements.Export where
  article := include_str "../../experiments/statements/matchRuntime.art"
  names := include_str "../../experiments/statements/matchRuntime.names"
  schemes := include_str "../../experiments/statements/matchRuntime.tsv"

def matchEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/matchEvaluation.art"
  names := include_str "../../experiments/statements/matchEvaluation.names"
  schemes := include_str "../../experiments/statements/matchEvaluation.tsv"

def matchSoundness : Statements.Export where
  article := include_str "../../experiments/statements/matchSoundness.art"
  names := include_str "../../experiments/statements/matchSoundness.names"
  schemes := include_str "../../experiments/statements/matchSoundness.tsv"

def openLibrary : Statements.Export where
  article := include_str "../../experiments/statements/openLibrary.art"
  names := include_str "../../experiments/statements/openLibrary.names"
  schemes := include_str "../../experiments/statements/openLibrary.tsv"

def openNamespace : Statements.Export where
  article := include_str "../../experiments/statements/openNamespace.art"
  names := include_str "../../experiments/statements/openNamespace.names"
  schemes := include_str "../../experiments/statements/openNamespace.tsv"

def openSyntax : Statements.Export where
  article := include_str "../../experiments/statements/openSyntax.art"
  names := include_str "../../experiments/statements/openSyntax.names"
  schemes := include_str "../../experiments/statements/openSyntax.tsv"

def openTyping : Statements.Export where
  article := include_str "../../experiments/statements/openTyping.art"
  names := include_str "../../experiments/statements/openTyping.names"
  schemes := include_str "../../experiments/statements/openTyping.tsv"

def openRuntime : Statements.Export where
  article := include_str "../../experiments/statements/openRuntime.art"
  names := include_str "../../experiments/statements/openRuntime.names"
  schemes := include_str "../../experiments/statements/openRuntime.tsv"

def openEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/openEvaluation.art"
  names := include_str "../../experiments/statements/openEvaluation.names"
  schemes := include_str "../../experiments/statements/openEvaluation.tsv"

def openSoundness : Statements.Export where
  article := include_str "../../experiments/statements/openSoundness.art"
  names := include_str "../../experiments/statements/openSoundness.names"
  schemes := include_str "../../experiments/statements/openSoundness.tsv"

def setClock (f : Nat → Nat) (s : State α) := {s with clock := f s.clock}
def setTypes (f : ValEnv → ValEnv) (g : TypeEnv) := {g with v := f g.v}
def setTypeCtors (f : CtorEnv → CtorEnv) (g : TypeEnv) := {g with c := f g.c}
def setAbbrevs (f : AbbrevEnv → AbbrevEnv) (g : TypeEnv) := {g with t := f g.t}
def setValueCtors (f : Names (Nat × Stamp) → Names (Nat × Stamp)) (e : SemEnv V) : SemEnv V := {e with c := f e.c}
def resForall (s p : A → Prop) : Prop := ∀ x, s x → p x
def setFst (p : A × B) (x : A) : Prop := x = p.1
def setSome (o : Option A) (x : A) : Prop := o = some x
noncomputable def conArity (e : NS A B (Nat × Stamp)) (k : Ident A B) : Nat := Lib.optionCase (nsLookup e k) 0 Prod.fst
def sameCtor (a b : Stamp) : Prop := a = b
noncomputable def reorderAll {K : Type _} [Nonempty K] {V : Type _} [Nonempty V] (names : List K) (b : List (K × V)) : List (K × V) :=
  names.map fun x => (x,the (Lib.lookup b x))

def articles := [("refBindings",refBindings), ("refSyntax",refSyntax),
  ("refTyping",refTyping), ("refResults",refResults),
  ("refPrimitives",refPrimitives), ("refEvaluation",refEvaluation),
  ("refConstructors",refConstructors), ("refSoundness",refSoundness),
  ("refArithmetic",refArithmetic), ("refReject",refReject),
  ("callSyntax",callSyntax), ("callRuntime",callRuntime), ("callEvaluation",callEvaluation), ("callSoundness",callSoundness),
  ("dataSyntax",dataSyntax), ("dataTyping",dataTyping), ("dataRuntime",dataRuntime), ("dataEvaluation",dataEvaluation),
  ("matchLibrary",matchLibrary), ("matchPatterns",matchPatterns), ("matchSyntax",matchSyntax), ("matchPatternTyping",matchPatternTyping),
  ("matchTyping",matchTyping), ("matchRuntime",matchRuntime), ("matchEvaluation",matchEvaluation), ("matchSoundness",matchSoundness),
  ("openLibrary",openLibrary), ("openNamespace",openNamespace), ("openSyntax",openSyntax), ("openTyping",openTyping),
  ("openRuntime",openRuntime), ("openEvaluation",openEvaluation), ("openSoundness",openSoundness)]

def operators := Environment.operators ++ [
  ("HOL4.ast.exp",0,"Ref.Expr"), ("HOL4.ast.op",0,"Op"), ("HOL4.ast.lop",0,"LogOp"),
  ("HOL4.ast.pat",0,"Pat"), ("HOL4.ast.ast_t",0,"AstTy"), ("HOL4.ast.locs",0,"Locs"),
  ("HOL4.ast.word_size",0,"WordSize"), ("HOL4.ast.prim_type",0,"Prim"), ("HOL4.ast.shape_assert",0,"Shape"),
  ("HOL4.semanticPrimitives.match_result",1,"Match"),
  ("HOL4.semanticPrimitives.exp_or_val",0,"(Branch Ref.Expr Val)"),
  ("HOL4.semanticPrimitives.v",0,"Val"),
  ("HOL4.typeSoundInvariants.store_t",0,"CellType"),
  ("HOL4.ffi.ffi_state",1,"Foreign"), ("HOL4.ffi.final_event",0,"FinalEvent"),
  ("HOL4.semanticPrimitives.abort",0,"Abort"), ("HOL4.semanticPrimitives.error_result",1,"Err"),
  ("HOL4.semanticPrimitives.result",2,"Result"), ("HOL4.semanticPrimitives.state",1,"State")]

def vocabulary :=
  (Source.vocabulary.map fun (n,v) => (n,match n with
    | "HOL4.typeSystem.type_e" => "Typed"
    | _ => (v.replace "model.Expr" "Ref.Expr").replace "model" "staticModel")) ++
  fromTheory "ast" [("Opapp","Op.call"), ("Letrec","Ref.Expr.letrec"), ("Opref","Op.alloc"), ("Opderef","Op.read"), ("Opassign","Op.write"),
    ("Lit","Ref.Expr.lit"), ("Ident","Ref.Expr.var"), ("Fun","Ref.Expr.fn"),
    ("Let","Ref.Expr.letE"), ("App","Ref.Expr.app"), ("Raise","Ref.Expr.raise"), ("Con","Ref.Expr.con"),
    ("Log","Ref.Expr.log"), ("If","Ref.Expr.ifE"), ("Andalso","LogOp.both"), ("Orelse","LogOp.either"),
    ("Mat","Ref.Expr.mat"), ("Handle","Ref.Expr.handle"), ("Tannot","Ref.Expr.typed"), ("Lannot","Ref.Expr.located"),
    ("Open","Ref.Expr.openE"), ("Assert","Ref.Expr.assert"),
    ("W8","WordSize.w8"), ("W64","WordSize.w64"), ("BoolT","Prim.bool"), ("IntT","Prim.int"), ("CharT","Prim.char"),
    ("StrT","Prim.str"), ("WordT","Prim.word"), ("Float64T","Prim.float64"),
    ("AnyA","Shape.any"), ("PrimA","Shape.prim"), ("ConsA","Shape.con"), ("TupleA","Shape.tuple"), ("ListA","Shape.list"),
    ("NoLocs","Locs.none"), ("Locs","Locs.span"),
    ("Atvar","AstTy.var"), ("Atfun","AstTy.fn"), ("Attup","AstTy.tup"), ("Atapp","AstTy.app"),
    ("Pany","Pat.any"), ("Pvar","Pat.var"), ("Plit","Pat.lit"), ("Pcon","Pat.con"), ("Pref","Pat.ref"),
    ("Pas","Pat.as"), ("Por","Pat.or"), ("Ptannot","Pat.typed"),
    ("pat_bindings","patNames"), ("pats_bindings","patsNames")] ++
  [("HOL4.bool.RES_FORALL","resForall"), ("HOL4.option.THE","the!"), ("HOL4.typeSysProps.type_pes","typePes"),
    ("HOL4.rich_list.REPLICATE","List.replicate"),
    ("HOL4.namespace.nsOpen","nsOpen"),
    ("HOL4.pair.setFST","setFst"), ("HOL4.bnfPrelims.optSET","setSome")] ++
  fromTheory "typeSystem" [("is_value","isValue"), ("recordtype\\.type_env\\.seldef\\.v_fupd","setTypes"),
    ("recordtype\\.type_env\\.seldef\\.c_fupd","setTypeCtors"), ("recordtype\\.type_env\\.seldef\\.t_fupd","setAbbrevs"),
    ("type_op","typeOp"), ("type_es","TypedList"),
    ("deBruijn_inc","shift"), ("deBruijn_subst","Ref.instantiate"), ("opt_bind_name","optBind"),
    ("tveLookup","localLookup"), ("lookup_varE","lookupE"), ("lookup_var","lookupVar"),
    ("check_freevars_ast","astFree"), ("check_type_names","astNames"), ("type_name_subst","astType"),
    ("type_p","TypedPat"), ("type_ps","TypedPats"),
    ("extend_dec_tenv","extendTypes"), ("open_tenv","openTypes"), ("tveMask","mask"), ("t_of","primType"),
    ("type_shape","typeShape"), ("type_shapes","typeShapes")] ++
  fromTheory "semanticPrimitives" ([
    ("find_recfun","findRec"), ("build_rec_env","buildRecEnv"), ("do_opapp","doOpApp"),
    ("Boolv","boolV Ref.Expr"), ("do_con_check","conCheck Stamp"), ("build_conv","buildConv Ref.Expr"),
    ("do_log","doLog Ref.Expr"), ("do_if","doIf Ref.Expr"), ("Exp","Branch.exp Ref.Expr Val"), ("Val","Branch.val Ref.Expr Val"), ("exp_or_val_CASE","branchCase Ref.Expr Val"),
    ("abort_CASE","abortCase"), ("error_result_CASE","errCase"), ("result_CASE","resultCase"),
    ("Rval","Result.val"), ("Rerr","failure"), ("Rraise","Err.raise"), ("Rabort","Err.abort"),
    ("Rtype_error","Abort.typeError"), ("Rtimeout_error","Abort.timeout"), ("Rffi_error","Abort.ffi"),
    ("bind_stamp","Stamp.exnStamp 0"), ("chr_stamp","Stamp.exnStamp 1"),
    ("div_stamp","Stamp.exnStamp 2"), ("subscript_stamp","Stamp.exnStamp 3"),
    ("bool_type_num","Nat.zero"), ("list_type_num","Nat.succ Nat.zero"), ("do_app","doApp"),
    ("No_match","Match.miss"), ("Match_type_error","Match.wrong"), ("Match","Match.hit"),
    ("match_result_CASE","matchCase"), ("lit_same_type","litSame"), ("same_ctor","sameCtor"),
    ("reorder_bindings","reorderAll!"), ("pmatch","pmatch Ref.Expr"), ("pmatch_list","pmatchList Ref.Expr"),
    ("can_pmatch_all","canMatch Ref.Expr"), ("bind_exn_v","bindExn"),
    ("extend_dec_env","extendEnv"), ("open_dec_env","openEnv"), ("v_to_list","toList Ref.Expr"), ("check_type","checkPrim Ref.Expr"),
    ("con_arity","conArity"), ("check_shape","checkShape Ref.Expr"), ("check_shapes","checkShapes Ref.Expr"),
    ("recordtype\\.sem_env\\.seldef\\.v_fupd","setVars"), ("recordtype\\.sem_env\\.seldef\\.c_fupd","setValueCtors")] ++
    [("refs","State.refs"), ("ffi","State.ffi"), ("clock","State.clock"), ("clock_fupd","setClock"),
     ("refs_fupd","setRefs"), ("ffi_fupd","setFfi"), ("next_type_stamp","State.nextType"),
     ("next_exn_stamp","State.nextExn")].map fun (f,v) => ("recordtype\\.state\\.seldef\\." ++ f,v)) ++
  fromTheory "typeSoundInvariants" [("ctMap_has_exns","hasExceptions"), ("ctMap_has_lists","hasLists"),
    ("ctMap_has_bools","hasBooleans"), ("good_ctMap","good")] ++
  fromTheory "evaluate" [("dec_clock","decClock"), ("evaluate","Ref.evaluate"), ("list_result","listResult"),
    ("evaluate_match","evaluateMatch")]

def symbols := Statements.symbols (articles.map Prod.snd) operators vocabulary
def checkedTable := Article.symbols.table `Hol2Lean.CakeML.Ref.Article.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Article.symbols
end Table

end Hol2Lean.CakeML.Ref.Article
