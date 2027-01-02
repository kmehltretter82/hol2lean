import Hol2Lean.CakeML.Constructors
import Hol2Lean.CakeML.Expansion
import Hol2Lean.CakeML.Certificates

namespace Hol2Lean.CakeML.Ref.Article
open Candle Candle.Faithful Store Environment
export Lib (cond hd el zip null isSome update odd insert invImage)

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

def opsLibrary : Statements.Export where
  article := include_str "../../experiments/statements/opsLibrary.art"
  names := include_str "../../experiments/statements/opsLibrary.names"
  schemes := include_str "../../experiments/statements/opsLibrary.tsv"

def opsSyntax : Statements.Export where
  article := include_str "../../experiments/statements/opsSyntax.art"
  names := include_str "../../experiments/statements/opsSyntax.names"
  schemes := include_str "../../experiments/statements/opsSyntax.tsv"

def opsTyping : Statements.Export where
  article := include_str "../../experiments/statements/opsTyping.art"
  names := include_str "../../experiments/statements/opsTyping.names"
  schemes := include_str "../../experiments/statements/opsTyping.tsv"

def opsRuntime : Statements.Export where
  article := include_str "../../experiments/statements/opsRuntime.art"
  names := include_str "../../experiments/statements/opsRuntime.names"
  schemes := include_str "../../experiments/statements/opsRuntime.tsv"

def opsEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/opsEvaluation.art"
  names := include_str "../../experiments/statements/opsEvaluation.names"
  schemes := include_str "../../experiments/statements/opsEvaluation.tsv"

def opsSoundness : Statements.Export where
  article := include_str "../../experiments/statements/opsSoundness.art"
  names := include_str "../../experiments/statements/opsSoundness.names"
  schemes := include_str "../../experiments/statements/opsSoundness.tsv"

-- Word, arithmetic, comparison, conversion, bit and foreign-call operators.
def primLibrary : Statements.Export where
  article := include_str "../../experiments/statements/primLibrary.art"
  names := include_str "../../experiments/statements/primLibrary.names"
  schemes := include_str "../../experiments/statements/primLibrary.tsv"

def primWords : Statements.Export where
  article := include_str "../../experiments/statements/primWords.art"
  names := include_str "../../experiments/statements/primWords.names"
  schemes := include_str "../../experiments/statements/primWords.tsv"

def primBits : Statements.Export where
  article := include_str "../../experiments/statements/primBits.art"
  names := include_str "../../experiments/statements/primBits.names"
  schemes := include_str "../../experiments/statements/primBits.tsv"

def primSyntax : Statements.Export where
  article := include_str "../../experiments/statements/primSyntax.art"
  names := include_str "../../experiments/statements/primSyntax.names"
  schemes := include_str "../../experiments/statements/primSyntax.tsv"

def primTyping : Statements.Export where
  article := include_str "../../experiments/statements/primTyping.art"
  names := include_str "../../experiments/statements/primTyping.names"
  schemes := include_str "../../experiments/statements/primTyping.tsv"

def primForeign : Statements.Export where
  article := include_str "../../experiments/statements/primForeign.art"
  names := include_str "../../experiments/statements/primForeign.names"
  schemes := include_str "../../experiments/statements/primForeign.tsv"

def primRuntime : Statements.Export where
  article := include_str "../../experiments/statements/primRuntime.art"
  names := include_str "../../experiments/statements/primRuntime.names"
  schemes := include_str "../../experiments/statements/primRuntime.tsv"

def primEvaluation : Statements.Export where
  article := include_str "../../experiments/statements/primEvaluation.art"
  names := include_str "../../experiments/statements/primEvaluation.names"
  schemes := include_str "../../experiments/statements/primEvaluation.tsv"

def setClock (f : Nat → Nat) (s : State α) := {s with clock := f s.clock}
def getPtrEq (s : State α) (i j : Nat) : Prop := s.ptrEq i j = true
noncomputable def setPtrEq (f : (Nat → Nat → Prop) → (Nat → Nat → Prop)) (s : State α) :=
  {s with ptrEq := fun i j => @decide (f (getPtrEq s) i j) (Classical.propDecidable _)}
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

def sumCase (x : A ⊕ B) (f : A → C) (g : B → C) : C := match x with | .inl a => f a | .inr b => g b
-- HOL4 orders the type arguments by first occurrence.
def inRight {B A} (x : B) : A ⊕ B := .inr x
def univ (_ : A) : Prop := True
def setData (f : α → α) (t : Foreign α) := {t with data := f t.data}
def setEvents (f : List Event → List Event) (t : Foreign α) := {t with events := f t.events}
noncomputable def theBool (v : Value E) : Prop := v = boolV True
noncomputable def strOrder (fast : Prop) (o : Order) : MLString → MLString → Prop :=
  Lib.cond fast (fastOrder o) (nameOrder o)
def wordsToChars (ws : List Byte) : List UInt8 := ws.map Words.wordToChar
def charsToWords (cs : List UInt8) : List Byte := cs.map Words.charToWord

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
  ("openRuntime",openRuntime), ("openEvaluation",openEvaluation), ("openSoundness",openSoundness),
  ("opsLibrary",opsLibrary), ("opsSyntax",opsSyntax), ("opsTyping",opsTyping),
  ("opsRuntime",opsRuntime), ("opsEvaluation",opsEvaluation), ("opsSoundness",opsSoundness),
  ("primLibrary",primLibrary), ("primWords",primWords), ("primBits",primBits), ("primSyntax",primSyntax),
  ("primTyping",primTyping), ("primForeign",primForeign), ("primRuntime",primRuntime), ("primEvaluation",primEvaluation)]

def operators := Environment.operators ++ [
  ("HOL4.ast.exp",0,"Ref.Expr"), ("HOL4.ast.op",0,"Op"), ("HOL4.ast.lop",0,"LogOp"),
  ("HOL4.ast.pat",0,"Pat"), ("HOL4.ast.ast_t",0,"AstTy"), ("HOL4.ast.locs",0,"Locs"),
  ("HOL4.ast.word_size",0,"WordSize"), ("HOL4.ast.prim_type",0,"Prim"), ("HOL4.ast.shape_assert",0,"Shape"),
  ("HOL4.semanticPrimitives.match_result",1,"Match"),
  ("HOL4.semanticPrimitives.eq_result",0,"EqResult"),
  ("HOL4.semanticPrimitives.exp_or_val",0,"(Branch Ref.Expr Val)"),
  ("HOL4.semanticPrimitives.v",0,"Val"),
  ("HOL4.typeSoundInvariants.store_t",0,"CellType"),
  ("HOL4.ffi.ffi_state",1,"Foreign"), ("HOL4.ffi.final_event",0,"FinalEvent"),
  ("HOL4.semanticPrimitives.abort",0,"Abort"), ("HOL4.semanticPrimitives.error_result",1,"Err"),
  ("HOL4.semanticPrimitives.result",2,"Result"), ("HOL4.semanticPrimitives.state",1,"State"),
  ("HOL4.ast.shift",0,"Shift"), ("HOL4.ast.div_round",0,"Rounding"), ("HOL4.ast.arith",0,"Arith"),
  ("HOL4.ast.opb",0,"Order"), ("HOL4.ast.test",0,"Test"), ("HOL4.semanticPrimitives.cmp_result",0,"CmpResult"),
  ("HOL4.binary_ieee.rounding",0,"FloatRounding"), ("HOL4.bool.itself",1,"Words.Itself"), ("HOL4.sum.sum",2,"Sum"),
  ("HOL4.ffi.ffi_outcome",0,"Outcome"), ("HOL4.ffi.shmem_op",0,"SharedOp"), ("HOL4.ffi.ffiname",0,"Channel"),
  ("HOL4.ffi.oracle_result",1,"Answer"), ("HOL4.ffi.ffi_result",1,"Reply"), ("HOL4.ffi.io_event",0,"Event")]

def vocabulary :=
  (Source.vocabulary.map fun (n,v) => (n,match n with
    | "HOL4.typeSystem.type_e" => "Typed"
    | _ => (v.replace "model.Expr" "Ref.Expr").replace "model" "staticModel")) ++
  fromTheory "ast" [("Opapp","Op.call"), ("Letrec","Ref.Expr.letrec"), ("Opref","Op.alloc"), ("Opderef","Op.read"), ("Opassign","Op.write"),
    ("ListAppend","Op.listAppend"), ("Equality","Op.equality"), ("PtrEq","Op.ptrEq"), ("ConfigGC","Op.configGC"),
    ("VfromList","Op.vfromList"), ("Vsub","Op.vsub"), ("Vlength","Op.vlength"), ("CopyVecVec","Op.copyVecVec"),
    ("Aalloc","Op.aalloc"), ("AallocEmpty","Op.aallocEmpty"), ("Asub","Op.asub"), ("Alength","Op.alength"),
    ("Aupdate","Op.aupdate"), ("CopyVecArr","Op.copyVecArr"), ("CopyArrVec","Op.copyArrVec"), ("CopyArrArr","Op.copyArrArr"),
    ("Implode","Op.implode"), ("Explode","Op.explode"), ("Strsub","Op.strsub"), ("Strlen","Op.strlen"),
    ("Strcat","Op.strcat"), ("CopyStrStr","Op.copyStrStr"), ("StrScanEq","Op.strScanEq"), ("StrScanNeq","Op.strScanNeq"),
    ("Aw8alloc","Op.aw8alloc"), ("Aw8sub","Op.aw8sub"), ("Aw8length","Op.aw8length"), ("Aw8update","Op.aw8update"),
    ("CopyAw8Aw8","Op.copyAw8Aw8"), ("Aw8ScanEq","Op.aw8ScanEq"), ("Aw8ScanNeq","Op.aw8ScanNeq"),
    ("Arith","Op.arith"), ("FromTo","Op.convert"), ("Test","Op.test"), ("PolyCompare","Op.polyCompare"), ("FFI","Op.ffi"),
    ("Aw8subBit","Op.aw8subBit"), ("Aw8updateBit","Op.aw8updateBit"), ("CopyStrAw8","Op.copyStrAw8"), ("CopyAw8Str","Op.copyAw8Str"),
    ("Lsl","Shift.left"), ("Lsr","Shift.right"), ("Asr","Shift.signed"), ("Ror","Shift.rotate"), ("shift_CASE","shiftCase"),
    ("TowardsZero","Rounding.towardZero"), ("RoundDown","Rounding.down"), ("div_round_CASE","roundingCase"),
    ("Add","Arith.add"), ("Sub","Arith.sub"), ("Mul","Arith.mul"), ("Div","Arith.div"), ("Mod","Arith.mod"),
    ("Neg","Arith.neg"), ("And","Arith.and"), ("Xor","Arith.xor"), ("Or","Arith.or"), ("Not","Arith.not"),
    ("Absolute","Arith.abs"), ("Sqrt","Arith.sqrt"), ("FMA","Arith.fma"), ("Shift","Arith.shift"), ("arith_CASE","arithCase"),
    ("Lt","Order.lt"), ("Gt","Order.gt"), ("Leq","Order.le"), ("Geq","Order.ge"), ("opb_CASE","orderCase"),
    ("Equal","Test.equal"), ("Compare","Test.compare"), ("AltCompare","Test.altCompare"),
    ("word_size_CASE","sizeCase"), ("prim_type_CASE","primCase"),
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
    ("HOL4.rich_list.REPLICATE","List.replicate"), ("HOL4.rich_list.SPLITP","splitProp"),
    ("HOL4.misc.shift_seq","shiftSeq"),
    ("HOL4.namespace.nsOpen","nsOpen"),
    ("HOL4.pair.setFST","setFst"), ("HOL4.bnfPrelims.optSET","setSome")] ++
  fromTheory "integer" [("int_of_num","Int.ofNat"), ("int_neg","Neg.neg Int _"),
    ("int_lt","LT.lt Int _"), ("int_le","LE.le Int _"), ("int_add","HAdd.hAdd Int Int Int _"),
    ("int_sub","HSub.hSub Int Int Int _"), ("int_mul","HMul.hMul Int Int Int _"), ("int_exp","Int.pow"),
    ("int_gt","GT.gt Int _"), ("int_ge","GE.ge Int _"),
    ("int_div","Int.fdiv"), ("int_mod","Int.fmod"), ("int_quot","Int.tdiv"), ("int_rem","Int.tmod"),
    ("ABS","absInt"), ("Num","Int.natAbs")] ++
  [("HOL4.arithmetic.DIV","Nat.div"), ("HOL4.arithmetic.MOD","Nat.mod"), ("HOL4.sum_num.SUM","Words.sumTo"),
    ("HOL4.sum.INL","Sum.inl"), ("HOL4.sum.INR","inRight"), ("HOL4.sum.sum_CASE","sumCase"),
    ("HOL4.bool.the_value","Words.Itself.mk"), ("HOL4.pred_set.UNIV","univ"), ("HOL4.pred_set.CARD","Words.card"),
    ("HOL4.integer_word.i2w","Words.ofInt!"), ("HOL4.fpSem.fix_NaN","fixNaN"), ("HOL4.fpSem.fp_cmp","floatOrder")] ++
  fromTheory "fcp" [("dimindex","Words.dimension"), ("fcp_index","Words.component!"), ("FCP","Words.tabulate"),
    (":+","Words.setComponent!")] ++
  fromTheory "bit" [("MOD_2EXP","Words.mod2"), ("DIV_2EXP","Words.div2"), ("BITS","Words.bitRange"),
    ("BIT","Words.testBit"), ("SBIT","Words.setBit")] ++
  fromTheory "words" [("dimword","Words.dimword"), ("w2n","Words.toNat!"), ("n2w","Words.ofNat"),
    ("word_2comp","Words.negate!"), ("word_add","Words.add!"), ("word_sub","Words.subtract!"),
    ("word_and","Words.both!"), ("word_or","Words.either!"), ("word_xor","Words.differ!"), ("word_msb","Words.msb!"),
    ("word_lsl","Words.shiftLeft!"), ("word_lsr","Words.shiftRight!"), ("word_asr","Words.shiftSigned!"),
    ("word_ror","Words.rotate!")] ++
  fromTheory "int_bitwise" [("int_not","Words.complement"), ("bits_of_num","Words.natProps"),
    ("bits_of_int","Words.intProps"), ("num_of_bits","Words.propsNat"), ("int_of_bits","Words.propsInt"),
    ("bits_bitwise","Words.zipBits"), ("int_bitwise","Words.propBitwise"), ("int_and","Words.intAnd"),
    ("int_or","Words.intOr"), ("int_xor","Words.intXor"), ("int_shift","Words.intShift")] ++
  fromTheory "binary_ieee" [("roundTiesToEven","FloatRounding.nearest"), ("roundTowardPositive","FloatRounding.up"),
    ("roundTowardNegative","FloatRounding.down"), ("roundTowardZero","FloatRounding.zero")] ++
  fromTheory "machine_ieee" ([("isNan","isNaN"), ("equal","equal"), ("lessThan","lt"), ("lessEqual","le"),
    ("greaterThan","gt"), ("greaterEqual","ge"), ("abs","abs"), ("negate","neg"), ("sqrt","sqrt"), ("add","add"),
    ("sub","sub"), ("mul","mul"), ("div","div"), ("mul_add","mulAdd")].map fun (n,v) =>
      ("fp64_" ++ n,s!"FloatOps.{v} floats")) ++
  fromTheory "ffi" ([("FFI_failed","Outcome.failed"), ("FFI_diverged","Outcome.diverged"),
    ("MappedRead","SharedOp.read"), ("MappedWrite","SharedOp.write"),
    ("ExtCall","Channel.external"), ("SharedMem","Channel.shared"),
    ("Oracle_return","Answer.back"), ("Oracle_final","Answer.final"), ("oracle_result_CASE","answerCase"),
    ("FFI_return","Reply.back"), ("FFI_final","Reply.final"), ("ffi_result_CASE","replyCase"),
    ("IO_event","Event.mk"), ("Final_event","FinalEvent.mk"), ("call_FFI","callForeign")] ++
    [("oracle","Foreign.oracle"), ("ffi_state","Foreign.data"), ("ffi_state_fupd","setData"),
      ("io_events","Foreign.events"), ("io_events_fupd","setEvents")].map fun (f,v) =>
        ("recordtype\\.ffi_state\\.seldef\\." ++ f,v)) ++
  fromTheory "mlstring" [("strlen","strlen"), ("strcat","strcat"),
    ("mlstring_le","nameLe"), ("mlstring_gt","nameGt"), ("mlstring_ge","nameGe"),
    ("fast_lt","fastLt"), ("fast_le","fastLe"), ("fast_gt","fastGt"), ("fast_ge","fastGe"),
    ("char_to_word8","Words.charToWord"), ("word8_to_char","Words.wordToChar"),
    ("scan_eq","scanEq"), ("scan_neq","scanNeq")] ++
  fromTheory "typeSystem" [("is_value","isValue"), ("recordtype\\.type_env\\.seldef\\.v_fupd","setTypes"),
    ("recordtype\\.type_env\\.seldef\\.c_fupd","setTypeCtors"), ("recordtype\\.type_env\\.seldef\\.t_fupd","setAbbrevs"),
    ("type_op","typeOp"), ("type_es","TypedList"),
    ("deBruijn_inc","shift"), ("deBruijn_subst","Ref.instantiate"), ("opt_bind_name","optBind"),
    ("tveLookup","localLookup"), ("lookup_varE","lookupE"), ("lookup_var","lookupVar"),
    ("check_freevars_ast","astFree"), ("check_type_names","astNames"), ("type_name_subst","astType"),
    ("type_p","TypedPat"), ("type_ps","TypedPats"),
    ("extend_dec_tenv","extendTypes"), ("open_tenv","openTypes"), ("tveMask","mask"), ("t_of","primType"),
    ("type_shape","typeShape"), ("type_shapes","typeShapes"),
    ("supported_test","testable"), ("supported_arith","arity?"), ("supported_conversion","convertible")] ++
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
    ("Eq_val","EqResult.val"), ("Eq_type_error","EqResult.typeError"), ("eq_result_CASE","eqResultCase"),
    ("sub_exn_v","subscriptExn Ref.Expr"), ("list_to_v","listToV Ref.Expr"),
    ("v_to_char_list","toCharList Ref.Expr"), ("vs_to_string","vsToString Ref.Expr"),
    ("copy_array","copyArray"), ("ctor_same_type","ctorSameType"),
    ("do_eq","doEq Ref.Expr"), ("do_eq_list","doEqList Ref.Expr"),
    ("Cmp_val","CmpResult.val"), ("Cmp_type_error","CmpResult.typeError"), ("cmp_result_CASE","cmpResultCase"),
    ("compare_int","compareInt"), ("compare_lit","compareLit"), ("compare_stamp","compareStamp"),
    ("do_compare","compareVal Ref.Expr"), ("do_compare_list","compareVals Ref.Expr"),
    ("chr_exn_v","chrExn Ref.Expr"), ("div_exn_v","divExn Ref.Expr"),
    ("ws_to_chars","wordsToChars"), ("chars_to_ws","charsToWords"),
    ("shift8_lookup","shiftWord (Twice (Twice (Twice Unit))) _"),
    ("shift64_lookup","shiftWord (Twice (Twice (Twice (Twice (Twice (Twice Unit)))))) _"),
    ("dest_Litv","getLit Ref.Expr"), ("the_Litv_IntLit","theInt Ref.Expr"), ("the_Litv_Char","theChar Ref.Expr"),
    ("the_Litv_Word8","theWord8 Ref.Expr"), ("the_Litv_Word64","theWord64 Ref.Expr"),
    ("the_Litv_Float64","theFloat Ref.Expr"), ("the_Boolv","theBool Ref.Expr"),
    ("num_cmp","natOrder"), ("int_cmp","intOrder"), ("str_cmp","strOrder"),
    ("do_test","doTest Ref.Expr"), ("do_arith","doArith Ref.Expr"), ("do_conversion","doConvert Ref.Expr"),
    ("recordtype\\.sem_env\\.seldef\\.v_fupd","setVars"), ("recordtype\\.sem_env\\.seldef\\.c_fupd","setValueCtors")] ++
    [("refs","State.refs"), ("ffi","State.ffi"), ("clock","State.clock"), ("clock_fupd","setClock"),
     ("refs_fupd","setRefs"), ("ffi_fupd","setFfi"), ("next_type_stamp","State.nextType"),
     ("next_exn_stamp","State.nextExn"), ("ptr_eq_oracle","getPtrEq"),
     ("ptr_eq_oracle_fupd","setPtrEq")].map fun (f,v) => ("recordtype\\.state\\.seldef\\." ++ f,v)) ++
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
