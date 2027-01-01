import Hol2Lean.Generate

open Hol2Lean

private def reject {α : Type} (x : Check α) (why : String) : Check Unit := do
  match x with
  | .error msg => unless msg.contains why do throw s!"expected '{why}', got '{msg}'"
  | .ok _ => throw s!"unexpected success, expected '{why}'"

private def checkReader : Check Unit := do
  let base := include_str "refl.art"
  let m ← readArticle base
  unless m.nodes.size == 1 && m.exports.size == 1 && m.stack.isEmpty do
    throw "bad reflexivity replay"
  let start := "6\nversion\n"
  reject (readArticle (start ++ "# comment\nbogus")) "line 4 (bogus): unknown command"
  reject (readArticle (start ++ "-7\nref")) "line 4 (ref): expected dictionary key -7"
  reject (readArticle (start ++ "nil\nrefl")) "line 4 (refl): expected term"
  reject (readArticle (start ++ "\"bad\\q\"")) "expected quoted"
  reject (readArticle (start ++ "01")) "expected canonical decimal"
  reject (readArticle (base.replace "\"x\"" "\"N.x\"")) "line 12 (var): expected global term variable"
  let _ ← readArticle (base.replace "\"x\"" "\"N\\.x\"")
  let x := start ++ "\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\n0\ndef\nvarTerm\n1\ndef\n"
  let hyp := x ++ "assume\n"
  let repeated := "1\nref\n1\nref\nnil\ncons\ncons\n1\nref\n"
  reject (readArticle (x ++ repeated ++ "axiom")) "line 23 (axiom): expected distinct hypotheses"
  reject (readArticle (hyp ++ repeated ++ "thm")) "line 24 (thm): expected distinct hypotheses"
  reject (readArticle (hyp ++ "nil\n1\nref\nthm")) "expected matching hypotheses and conclusion"
  let valid ← readArticle (hyp ++ "1\nref\nnil\ncons\n1\nref\nthm")
  unless valid.exports[0]!.proof.seq.hyps.length == 1 do throw "lost hypothesis"
  -- Keep the equality used by assume under the variable consumed by absThm.
  let abs := (base.replace "var\n" "var\n4\ndef\n").replace "refl\nnil\n" "refl\n4\nref\n"
  reject (readArticle (abs.replace "thm" "assume\nabsThm")) "expected binder not free"
  let bad := (include_str "../experiments/list-export/hol4/listPilot.art").replace
    "13\nref\neqMp\n\"HOL4.bool." "13\nref\nthm\n\"HOL4.bool."
  reject (readArticle bad) "line 85 (thm): expected term"
  let renamed := (include_str "shortcut.art").replace "\"l" "\"renamed"
  let shortcut ← readArticle (start ++ renamed)
  unless shortcut.exports.size == 3 do throw "bad shortcut fixture"
  reject shortcut.resolve "target presented as import"
  let v : Var := ⟨"x",.param "A"⟩
  let w : Var := ⟨"x",.bool⟩
  let idEq := fun u : Var =>
    let t := (Term.free u).abstractVar u
    t.eq t
  reject (Seq.mkChecked [idEq w, idEq ⟨"y",.bool⟩] (.free w)) "expected distinct hypotheses"
  let distinct := [idEq w, idEq v]
  unless (← Seq.mkChecked distinct (.free w)).hyps == distinct do throw "changed distinct hypotheses"
  let σ : Subst := ⟨[("A",.bool)], [(w,.free w)]⟩
  let input := (Term.free w).abstractVar v
  unless σ.term input == .lam .bool (.free w) do throw "type substitution captured a free variable"
  let τ : Subst := {σ with terms := [(w,.const "HOL4.bool.T" .bool)]}
  let pair := ((Term.free v).eq (.free w)).abstractVar v
  unless τ.term pair == .lam .bool ((Term.bound 0 .bool).eq (.const "HOL4.bool.T" .bool)) &&
      τ.term (.free v) == .const "HOL4.bool.T" .bool do throw "substitution order or capture"
  let f := givenFact 0 ⟨[],(.free w)⟩
  reject ((Rule.sym f).check 1) "expected an equality theorem"
  reject (Reference.resolve f.seq) "missing interpretation"

#eval IO.ofExcept checkReader

namespace Hol2Lean.Small
run_cmd do
  let m ← Lean.ofExcept (readArticle (include_str "refl.art"))
  let n := m.nodes[0]!
  let src ← Lean.ofExcept (Render.node n)
  Lean.Elab.Command.elabCommand (← Lean.ofExcept
    (Lean.Parser.runParserCategory (← Lean.getEnv) `command src))
example (p : Prop) : p = p := n16 p
end Hol2Lean.Small

-- Regression for loss of a source assumption at the declaration boundary.
namespace Hol2Lean.WithHypothesis
run_cmd do
  let src := "6\nversion\n\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n0\ndef\nassume\n0\nref\nnil\ncons\n0\nref\nthm\n"
  let m ← Lean.ofExcept (readArticle src)
  let n := m.nodes[0]!
  let decl ← Lean.ofExcept (Render.node n)
  Lean.Elab.Command.elabCommand (← Lean.ofExcept
    (Lean.Parser.runParserCategory (← Lean.getEnv) `command decl))
example : ∀ p : Prop, p → p := n12
end Hol2Lean.WithHypothesis

namespace Hol2Lean.VocabularyTest

def emptyPair (α : Type u) : List α × List α := ([], [])

private def interp : Render.Interpretation :=
  let l := Ty.list (.param "A")
  { operators := [("Test.pair", 2, "Prod"), ("Test.atom", 0, "Nat")]
    constants := [("Test.value", .binary "Test.pair" l l, "emptyPair")] }

private def input : String :=
  let a := "\"HOL4.list.list\"\ntypeOp\n\"Test.atom\"\ntypeOp\nnil\nopType\nnil\ncons\nopType\n"
  "6\nversion\n\"Test.value\"\nconst\n\"Test.pair\"\ntypeOp\n" ++ a ++ a ++
    "nil\ncons\ncons\nopType\nconstTerm\nrefl\n"

private def checkVocabulary : Check (Array String) := do
  let v := interp.vocabulary
  reject (readArticle input) "unknown constant Test.value"
  reject (readArticle input [] {v with operators := [("Test.atom",0)]}) "Test.pair/2"
  reject (readArticle input [] {v with operators := [("Test.atom",2)]}) "Test.atom/0"
  reject (readArticle input [] {v with constants := v.constants ++ v.constants}) "duplicate"
  reject (readArticle input [] {v with constants := [("=", .bool)]}) "already defined"
  let n := (← readBytes input.toUTF8 [] v).machine.nodes[0]!
  reject (Render.node n) "missing constant interpretation"
  let bad := {interp with constants := [("Test.value", .bool, "True")]}
  reject (Render.node n (interp := bad)) "wrong type scheme"
  let a := Ty.param "A"
  let s := Ty.binary "Test.pair" a a
  let σ : Subst := {types := [("A", .bool)]}
  unless σ.ty s == .binary "Test.pair" .bool .bool do throw "missed type argument"
  reject (s.instanceArgs (.binary "Test.pair" .bool .nat)) "inconsistent"
  let tri : Vocabulary := {operators := [("Test.namespace",3)]}
  let scheme ← tri.typeOfOp "Test.namespace" [a,.param "B",a]
  let actual ← tri.typeOfOp "Test.namespace" [.bool,.nat,.bool]
  unless (← scheme.instanceArgs actual) == [.bool,.nat] do throw "wrong ternary parameter order"
  unless σ.ty scheme == .ternary "Test.namespace" .bool (.param "B") .bool do
    throw "missed a ternary substitution"
  reject (scheme.instanceArgs (.ternary "Test.namespace" .bool .nat .nat)) "inconsistent"
  reject (scheme.instanceArgs (.ternary "Test.other" .bool .nat .bool)) "different type constructors"
  reject (tri.typeOfOp "Test.namespace" [.bool,.nat]) "Test.namespace/2"
  reject (readArticle input [] {tri with operators := [("Test.namespace",4)]}) "unsupported"
  return #[← Render.node n (interp := interp), ← Render.output "rendered" n.toFact (interp := interp)]

run_cmd elaborateDeclarations (← Lean.ofExcept checkVocabulary)

example : emptyPair Nat = emptyPair Nat := rendered

-- A unary operator applied to a type variable.
private def unary : Render.Interpretation :=
  { operators := [("Test.option", 1, "Option")]
    constants := [("Test.none", .binary "Test.option" (.param "A") (.param "A"), "Option.none")] }

private def checkUnary : Check (Array String) := do
  let src := "6\nversion\n\"Test.none\"\nconst\n\"Test.option\"\ntypeOp\n\"A\"\nvarType\nnil\ncons\nopType\nconstTerm\nrefl\n"
  let v := unary.vocabulary
  reject (readArticle src [] {v with operators := [("Test.option",2)]}) "Test.option/1"
  let n := (← readBytes src.toUTF8 [] v).machine.nodes[0]!
  return #[← Render.node n (stem := "u") (interp := unary),
    ← Render.output "renderedUnary" n.toFact (stem := "u") (interp := unary)]

run_cmd elaborateDeclarations (← Lean.ofExcept checkUnary)

example : (none : Option Nat) = none := renderedUnary Nat
end Hol2Lean.VocabularyTest
