import Hol2Lean.Candle.Faithful.Table

/- Candle's definitions in the argument order of HOL4's holSyntax, and the
   symbol table for its statements. -/
namespace Hol2Lean.Candle.Faithful
open Classical Standard

def typeCase (t : HolType) (f₀ : MLString → β) (f₁ : MLString → List HolType → β) : β :=
  match t with | .tyvar n => f₀ n | .tyapp n l => f₁ n l

def termCase (t : Term) (f₀ f₁ : MLString → HolType → β) (f₂ f₃ : Term → Term → β) : β :=
  match t with | .var n a => f₀ n a | .const n a => f₁ n a | .comb f x => f₂ f x | .abs v b => f₃ v b

def updateCase (u : Update) (f₀ : List (MLString × Term) → Term → β)
    (f₁ : MLString → Term → MLString → MLString → β) (f₂ : MLString → Nat → β)
    (f₃ : MLString → HolType → β) (f₄ : Term → β) : β :=
  match u with
  | .constSpec l p => f₀ l p | .typeDefn n p a r => f₁ n p a r | .newType n k => f₂ n k
  | .newConst n a => f₃ n a | .newAxiom p => f₄ p

mutual
  def typeSize : HolType → Nat
    | .tyvar n => 1 + nameSize n
    | .tyapp n l => 1 + (nameSize n + typesSize l)
  def typesSize : List HolType → Nat
    | [] => 0
    | a :: l => 1 + (typeSize a + typesSize l)
end

def termSize : Term → Nat
  | .var n a | .const n a => 1 + (nameSize n + typeSize a)
  | .comb f x | .abs f x => 1 + (termSize f + termSize x)

def updateSize : Update → Nat
  | .constSpec l p => 1 + (listSize (pairSize nameSize termSize) l + termSize p)
  | .typeDefn n p a r => 1 + (nameSize n + (termSize p + (nameSize a + nameSize r)))
  | .newType n k => 1 + (nameSize n + k)
  | .newConst n a => 1 + (nameSize n + typeSize a)
  | .newAxiom p => 1 + termSize p

def sizeOfTerm : Term → Nat
  | .var .. | .const .. => 1
  | .comb f x => 1 + sizeOfTerm f + sizeOfTerm x
  | .abs _ t => 2 + sizeOfTerm t

def raconv (e : Bindings) (p : Term × Term) : Prop := Raconv e p.1 p.2

/-- HOL4's TERM_CMP. In the kernel it only occurs inside ORDA, which treats
    variables and abstractions differently. -/
def compareTerm : Term → Term → Ordering
  | .var x a, .var y b | .const x a, .const y b => next (compareName x y) (compareType a b)
  | .comb f x, .comb g y | .abs f x, .abs g y => next (compareTerm f g) (compareTerm x y)
  | .var .., _ => .lt
  | _, .var .. => .gt
  | .const .., _ => .lt
  | _, .const .. => .gt
  | .comb .., _ => .lt
  | _, .comb .. => .gt

def typeLt (a b : HolType) : Prop := compareType a b = .lt
def termLt (s t : Term) : Prop := compareTerm s t = .lt
def ordav (e : Bindings) (s t : Term) : Ordering := compareVar s t (compareTerm s t) e
def alphaLt (s t : Term) : Prop := orda [] s t = .lt
def hypsetOk (l : List Term) : Prop := sorted alphaLt l

noncomputable def primes (t : Term) (x : List UInt8) (a : HolType) : Nat :=
  (variantSpec t (.implode x) a).2.choose
def variantOf (t : Term) (x : List UInt8) (a : HolType) : MLString := variant t (.implode x) a
def instCoreOf (e : Bindings) (i : TySub) (t : Term) : InstResult := instCore i e t

def symbols : List (String × String) := Lib.symbols ++ [
  ("HOL4.alist.alist_to_fmap", "alistToFmap"), ("HOL4.finite_map.FDOM", "fdom"),
  ("HOL4.finite_map.FEMPTY", "fempty"), ("HOL4.finite_map.FLOOKUP", "flookup"),
  ("HOL4.finite_map.FRANGE", "frange"), ("HOL4.finite_map.FUPDATE", "fupdate"),
  ("HOL4.mlstring.explode", "MLString.bytes"), ("HOL4.mlstring.implode", "MLString.implode"),
  ("HOL4.mlstring.mlstring_lt", "nameLt"), ("HOL4.mlstring.mlstring_size", "nameSize"),
  ("HOL4.holSyntaxLib.ALPHAVARS", "alphaPair"), ("HOL4.holSyntaxLib.CLASH", "clashed"),
  ("HOL4.holSyntaxLib.Clash", "Result.clash"), ("HOL4.holSyntaxLib.INORDER_INSERT", "inorderInsert"),
  ("HOL4.holSyntaxLib.IS_CLASH", "isClash"), ("HOL4.holSyntaxLib.IS_RESULT", "isResult"),
  ("HOL4.holSyntaxLib.LIST_INSERT", "listInsert"), ("HOL4.holSyntaxLib.LIST_UNION", "listUnion"),
  ("HOL4.holSyntaxLib.RESULT", "Result.value"), ("HOL4.holSyntaxLib.REV_ASSOCD", "revAssocd"),
  ("HOL4.holSyntaxLib.Result", "Result.result"), ("HOL4.holSyntaxLib.STRING_SORT", "stringSort"),
  ("HOL4.holSyntax.===", "equation"), ("HOL4.holSyntax.ACONV", "Raconv []"),
  ("HOL4.holSyntax.Abs", "Term.abs"), ("HOL4.holSyntax.CLOSED", "Closed"),
  ("HOL4.holSyntax.Comb", "Term.comb"), ("HOL4.holSyntax.Const", "Term.const"),
  ("HOL4.holSyntax.ConstSpec", "Update.constSpec"), ("HOL4.holSyntax.INST", "inst"),
  ("HOL4.holSyntax.INST_CORE", "instCoreOf"), ("HOL4.holSyntax.NewAxiom", "Update.newAxiom"),
  ("HOL4.holSyntax.NewConst", "Update.newConst"), ("HOL4.holSyntax.NewType", "Update.newType"),
  ("HOL4.holSyntax.ORDA", "orda"), ("HOL4.holSyntax.ORDAV", "ordav"),
  ("HOL4.holSyntax.RACONV", "raconv"), ("HOL4.holSyntax.TERM_CMP", "compareTerm"),
  ("HOL4.holSyntax.TERM_IMAGE", "image"), ("HOL4.holSyntax.TERM_REMOVE", "remove"),
  ("HOL4.holSyntax.TERM_UNION", "Standard.union"), ("HOL4.holSyntax.TYPE_CMP", "compareType"),
  ("HOL4.holSyntax.TYPE_SUBST", "typeSubst"), ("HOL4.holSyntax.Tyapp", "HolType.tyapp"),
  ("HOL4.holSyntax.TypeDefn", "Update.typeDefn"), ("HOL4.holSyntax.Tyvar", "HolType.tyvar"),
  ("HOL4.holSyntax.VARIANT", "variantOf"), ("HOL4.holSyntax.VARIANT_PRIMES", "primes"),
  ("HOL4.holSyntax.VFREE_IN", "freeIn"), ("HOL4.holSyntax.VSUBST", "vsubst"),
  ("HOL4.holSyntax.Var", "Term.var"), ("HOL4.holSyntax.alpha_lt", "alphaLt"),
  ("HOL4.holSyntax.axexts_of_upd", "axextsOfUpd"), ("HOL4.holSyntax.codomain", "codomain"),
  ("HOL4.holSyntax.conexts_of_upd", "conextsOfUpd primitives"),
  ("HOL4.holSyntax.consts_of_upd", "constsOfUpd primitives"), ("HOL4.holSyntax.dest_var", "destVar"),
  ("HOL4.holSyntax.domain", "domain"), ("HOL4.holSyntax.extends", "Extends"),
  ("HOL4.holSyntax.has_type", "HasType"), ("HOL4.holSyntax.hypset_ok", "hypsetOk"),
  ("HOL4.holSyntax.init_ctxt", "initCtxt"), ("HOL4.holSyntax.is_std_sig", "StdSig"),
  ("HOL4.holSyntax.sizeof", "sizeOfTerm"), ("HOL4.holSyntax.term_CASE", "termCase"),
  ("HOL4.holSyntax.term_lt", "termLt"), ("HOL4.holSyntax.term_ok", "TermOk"),
  ("HOL4.holSyntax.term_size", "termSize"), ("HOL4.holSyntax.theory_ok", "TheoryOk"),
  ("HOL4.holSyntax.tvars", "tvars"), ("HOL4.holSyntax.type_CASE", "typeCase"),
  ("HOL4.holSyntax.type_lt", "typeLt"), ("HOL4.holSyntax.type_ok", "TypeOk"),
  ("HOL4.holSyntax.type_size", "typeSize"), ("HOL4.holSyntax.typeof", "typeof"),
  ("HOL4.holSyntax.types_of_upd", "typesOfUpd primitives"), ("HOL4.holSyntax.tyvars", "tyvars"),
  ("HOL4.holSyntax.update_CASE", "updateCase"), ("HOL4.holSyntax.update_size", "updateSize"),
  ("HOL4.holSyntax.updates", "Updates"), ("HOL4.holSyntax.welltyped", "welltyped"),
  ("HOL4.holSyntax.|-", "Proves primitives"),
  -- These only occur in HOL4's internal encodings of datatypes and recursion.
  ("HOL4.bool.TYPE_DEFINITION", "uninterpreted"), ("HOL4.relation.WF", "uninterpreted"),
  ("HOL4.relation.WFREC", "uninterpreted"),
  ("HOL4.holSyntax.update_ABS", "uninterpreted"), ("HOL4.holSyntax.update_CONS", "uninterpreted"),
  ("HOL4.holSyntax.update_REP", "uninterpreted")]

def operators : List (String × Nat × String) := Lib.operators ++ [
  ("HOL4.holSyntax.type", 0, "HolType"), ("HOL4.holSyntax.term", 0, "Term"),
  ("HOL4.holSyntax.update", 0, "Update"), ("HOL4.mlstring.mlstring", 0, "MLString"),
  ("HOL4.string.char", 0, "UInt8"), ("HOL4.ternaryComparisons.ordering", 0, "Ordering"),
  ("HOL4.finite_map.fmap", 2, "FMap"), ("HOL4.sum.sum", 2, "Sum"), ("HOL4.holSyntaxLib.result", 1, "Result")]

def library : Statements.Export where
  article := include_str "../../../experiments/statements/holSyntaxLibrary.art"
  names := include_str "../../../experiments/statements/holSyntaxLibrary.names"
  schemes := include_str "../../../experiments/statements/holSyntaxLibrary.tsv"

def definitions : Statements.Export where
  article := include_str "../../../experiments/statements/holSyntax.art"
  names := include_str "../../../experiments/statements/holSyntax.names"
  schemes := include_str "../../../experiments/statements/holSyntax.tsv"

def table := Statements.symbols [library, definitions] operators symbols

end Hol2Lean.Candle.Faithful
