import Hol2Lean.Candle.Inputs
import Hol2Lean.Candle.Correspondence
import Hol2Lean.Generate

namespace Hol2Lean.Candle

scoped instance (priority := high) {α : Type u} {ε : Type v} [h : Nonempty α] :
    Nonempty (Exc α ε) := h.elim fun x => ⟨.success x⟩

namespace Source

private def operators : List (String × Nat × String) := [
  ("HOL4.holSyntax.type", 0, "HolType"), ("HOL4.holSyntax.term", 0, "Term"),
  ("HOL4.holSyntax.update", 0, "Update"), ("HOL4.holKernel.hol_refs", 0, "Refs"),
  ("HOL4.holKernel.thm", 0, "Thm"), ("HOL4.holKernel.hol_exn", 0, "HolExn"),
  ("HOL4.mlstring.mlstring", 0, "MLString"), ("HOL4.string.char", 0, "UInt8"),
  ("HOL4.num.num", 0, "Nat"), ("HOL4.pair.prod", 2, "Prod"),
  ("HOL4.finite_map.fmap", 2, "FMap"), ("HOL4.ml_monadBase.exc", 2, "Exc")]

private def symbols : List (String × String) :=
  let field := "HOL4.holKernel.recordtype\\.hol_refs\\.seldef\\.the_"
  [
  ("HOL4.bool.?", "Exists"), ("HOL4.bool.F", "False"), ("HOL4.bool.~", "Not"),
  ("HOL4.bool.\\\\/", "Or"), ("HOL4.bool.IN", "holds"),
  ("HOL4.pair.,", "Prod.mk"), ("HOL4.pair.FST", "Prod.fst"),
  ("HOL4.pair.SND", "Prod.snd"), ("HOL4.pair.pair_CASE", "pairCase"),
  ("HOL4.combin.S", "combinS"), ("HOL4.combin.o", "compose"),
  ("HOL4.arithmetic.BIT1", "bit1"), ("HOL4.arithmetic.BIT2", "bit2"),
  ("HOL4.arithmetic.ZERO", "Nat.zero"), ("Unwanted.id", "numeral"),
  ("HOL4.mlstring.implode", "MLString.implode"), ("HOL4.string.CHR", "UInt8.ofNat"),
  ("HOL4.alist.alist_to_fmap", "alistToFmap"), ("HOL4.list.EVERY", "every"),
  ("HOL4.list.EXISTS", "existsIn"), ("HOL4.list.MAP", "List.map"),
  ("HOL4.list.FLAT", "List.flatten"), ("HOL4.list.LIST_TO_SET", "listSet"),
  ("HOL4.ml_monadBase.M_success", "Exc.success"), ("HOL4.ml_monadBase.M_failure", "failure"),
  ("HOL4.ml_monadBase.exc_CASE", "excCase"), ("HOL4.ml_monadBase.st_ex_bind", "stExBind"),
  ("HOL4.ml_monadBase.st_ex_return", "stExReturn"),
  ("HOL4.holKernel.REFL", "REFL"), ("HOL4.holKernel.Sequent", "Thm.sequent"),
  ("HOL4.holKernel.safe_mk_eq", "safeMkEq"),
  (field ++ "context", "Refs.context"), (field ++ "axioms", "Refs.axioms"),
  (field ++ "type_constants", "Refs.typeConstants"), (field ++ "term_constants", "Refs.termConstants"),
  ("HOL4.holKernelProof.CONTEXT", "CONTEXT _o"), ("HOL4.holKernelProof.STATE", "STATE _o"),
  ("HOL4.holKernelProof.TERM", "TERM _o"), ("HOL4.holKernelProof.THM", "THM _o"),
  ("HOL4.holKernelProof.TYPE", "TYPE _o"), ("HOL4.holKernelProof.lift_tm", "liftTm"),
  ("HOL4.holKernelProof.term_type", "termType"), ("HOL4.holSyntax.===", "equation"),
  ("HOL4.holSyntax.ACONV", "SyntaxOps.aconv _o"), ("HOL4.holSyntax.Abs", "Term.abs"),
  ("HOL4.holSyntax.Comb", "Term.comb"), ("HOL4.holSyntax.Const", "Term.const"),
  ("HOL4.holSyntax.INST", "SyntaxOps.inst _o"), ("HOL4.holSyntax.TERM_IMAGE", "SyntaxOps.image _o"),
  ("HOL4.holSyntax.TERM_REMOVE", "SyntaxOps.remove _o"),
  ("HOL4.holSyntax.TERM_UNION", "SyntaxOps.union _o"), ("HOL4.holSyntax.Tyapp", "HolType.tyapp"),
  ("HOL4.holSyntax.VFREE_IN", "SyntaxOps.freeIn _o"), ("HOL4.holSyntax.VSUBST", "SyntaxOps.vsubst _o"),
  ("HOL4.holSyntax.Var", "Term.var"), ("HOL4.holSyntax.axexts_of_upd", "axextsOfUpd"),
  ("HOL4.holSyntax.codomain", "codomain"), ("HOL4.holSyntax.conexts_of_upd", "conextsOfUpd _o"),
  ("HOL4.holSyntax.consts_of_upd", "constsOfUpd _o"),
  ("HOL4.holSyntax.extends", "Operations.extendsCtxt _o"),
  ("HOL4.holSyntax.has_type", "HasType"), ("HOL4.holSyntax.init_ctxt", "initCtxt"),
  ("HOL4.holSyntax.term_ok", "TermOk"), ("HOL4.holSyntax.theory_ok", "TheoryOk"),
  ("HOL4.holSyntax.type_ok", "TypeOk"), ("HOL4.holSyntax.typeof", "typeof"),
  ("HOL4.holSyntax.types_of_upd", "typesOfUpd _o"), ("HOL4.holSyntax.welltyped", "welltyped"),
  ("HOL4.holSyntax.|-", "Proves _o")]

def interpretation (schemes : String) : Check Render.Interpretation := do
  let i ← HOL4.interpretation schemes operators symbols
  unless i.constants.length == symbols.length do throw "unexpected Candle constant inventory"
  return {i with binders := " (_o : Operations) (_preserves : PreservesTheory _o)",
                 arguments := " _o _preserves"}

/-- Each axiom command is checked at its own rendered type. The line number
    selects a proof, never a replacement conclusion. -/
def inputs : List (Nat × String) := [
  (1204,"Imports.i6"), (1342,"Imports.i4 a0"), (1381,"Imports.i1"), (1541,"Imports.i7"),
  (3153,"eqSym a0"), (3484,"andImp"), (3720,"impCongr"),
  (4234,"fun _ => rfl"), (5167,"bindDef a0 a1 a2 a3"), (6065,"existsDef a0"),
  (7204,"pairCases a0 a1"), (9190,"fun _ => False.elim"), (9834,"Imports.i5 a0"),
  (10449,"excInjective a0 a1"), (10769,"rfl"), (11594,"allEq a0"),
  (12032,"impClauses"), (16490,"fun _ _ _ => rfl"), (18977,"fun _ _ => rfl"),
  (21455,"provesRules _o"), (22768,"fun _ _ => rfl"), (23095,"eqClauses"),
  (23497,"andClauses"), (24255,"fun _ h => h.2 h.1"), (24382,"byContra"),
  (25071,"fun _ h hn => hn h"), (25288,"disjSyllogism"), (25689,"contrapositive"),
  (27578,"fun _ _ => rfl"), (28049,"fun _ _ => rfl"),
  (32834,"orPerm _v0 _v1 _v2"), (33029,"impOrSwap"), (33209,"_preserves"),
  (34018,"initTheoryOk _o"), (38813,"boolCases"), (39117,"orDef"),
  (41217,"typeofDef"), (41886,"fun _ _ => rfl"), (42216,"fun _ _ => rfl"),
  (42534,"fun _ => rfl"), (43320,"termTypeOk _o _preserves"), (48734,"fun _ _ => rfl"),
  (56111,"impOr"), (59947,"excDistinct a0 a1"), (60141,"negation"),
  (60376,"Imports.i2 a0"), (61646,"rfl"), (62148,"excCaseEq a0 a1 a2"),
  (62519,"fun _ => rfl"), (63029,"pairEq a0 a1"), (65379,"excCases a0 a1"),
  (67298,"safeMkEqOk _o _preserves _v0 _v1 _v2 _v3 _v4 _v5")]

def choiceInputs : List Nat := [24382, 25689, 33029, 38813, 56111, 60141]

def checkInputs (m : Machine) (links : List (Nat × String)) : Check Unit := do
  let required := m.nodes.toList.filterMap fun n =>
    match n.rule with | .external _ => some n.line | _ => none
  for line in required do
    unless (links.lookup line).isSome do throw s!"missing Candle input at line {line}"
  unless required == links.map Prod.fst do throw "unexpected or repeated Candle input"

def render (i : Render.Interpretation) (n : Node) : Check String := do
  let resolve (_ : Seq) : Check String := do
    let some proof := inputs.lookup n.line | throw s!"unknown Candle input {n.line}"
    return proof
  Render.node n "n" resolve i

def schemes := include_str "../../experiments/candle/candleRefl.tsv"
def article := include_str "../../experiments/candle/candleRefl.art"

def read (bytes : ByteArray) : Check (Article bytes) := do
  let i ← interpretation schemes
  let a ← readBytes bytes [] i.vocabulary
  let target ← checkTarget a.machine
  checkInputs a.machine inputs
  return ⟨i,a,target⟩

end Source
end Hol2Lean.Candle
