import Hol2Lean.Standard

open Hol2Lean Hol2Lean.Replay

-- Independent statements of the 11 reference exports, in source order.
example : d2 = d1 Prop (fun p => p) := p0e186
example : d5 = fun p => d4 p d2 := p0e335
example : d0 = ((fun p : Prop => p) = (fun p => p)) := p0e347
example (α : Type u) [Nonempty α] : d1 α = fun p => p = fun _ => d0 := p0e383 α
example : d4 = fun p q => d3 p q = p := p0e408
example : d3 = fun p q =>
    (fun f : Prop → Prop → Prop => f p q) = fun f => f d0 d0 := p0e420
example (α : Type u) [Nonempty α] : d6 α = fun p =>
    d1 Prop (fun q => d4 (d1 α (fun x => d4 (p x) q)) q) := p0e484 α
example : d7 = fun p q => d1 Prop (fun r => d4 (d4 p r) (d4 (d4 q r) r)) := p0e551
example (α : Type u) [Nonempty α] : d8 α = fun p =>
    d3 (d6 α p) (d1 α (fun x => d1 α (fun y => d4 (d3 (p x) (p y)) (x = y)))) := p0e643 α
example (α : Type u) [Nonempty α] : d9 α = fun t x y =>
    Classical.epsilon (fun z => d3 (d4 (t = d0) (z = x)) (d4 (t = d2) (z = y))) := p0e789 α
example (α : Type u) [Nonempty α] (β : Type v) [Nonempty β] :
    d1 (α → β) (fun f => (fun x => f x) = f) := p1e361 α β

private def reject {α} (result : Check α) (why : String) : Check Unit := do
  match result with
  | .error msg => unless msg.contains why do throw s!"expected {why}, got {msg}"
  | .ok _ => throw s!"unexpected success, expected {why}"

private def controls : Check Unit := do
  let src := "6\nversion\n"
  reject (readArticle (src ++ "pop")) "line 3 (pop): expected object"
  reject (readArticle (src ++ "nil\nhdTl")) "expected nonempty list"
  let badList := src ++ "nil\n\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n"
  reject (readArticle (badList ++ "assume\ndefineConstList")) "expected an equality theorem"
  reject (readArticle (badList ++ "refl\ndefineConstList")) "additional free variable"
  let openBody := "\"x\"\n\"bool\"\ntypeOp\nnil\nopType\nvar\nvarTerm\n"
  reject (readArticle (src ++ "\"K\"\n" ++ openBody ++ "defineConst")) "expected closed"
  let t : Term := .const "HOL4.bool.T" .bool
  let hidden := Term.lam (.param "A") t
  reject ((Rule.defineConst ⟨"K",0,hidden.eq hidden⟩).check 0) "extra type variables"
  let ident : Definition := ⟨"I",0,.lam (.param "A") (.bound 0 (.param "A"))⟩
  reject (ident.instantiate (.fn .bool (.list .bool))) "inconsistent constant type"
  let _ ← ident.instantiate (.fn .bool .bool)
  let [(label,defs), (ext,proof)] := standardArticles | throw "wrong standard fixtures"
  reject (Library.standard.compile ext proof) "unknown constant Data.Bool.!"
  let (lib,p) ← Library.standard.compile label defs
  unless p.outputs.size == 10 && p.outputs.all (·.fact.imports.isEmpty) do
    throw "unexpected definition obligations"
  reject (lib.compile "again" defs) "constant already defined"
  for name in ["p0e347", "p0e383", "Imports.eta"] do
    let missing := {lib with exports := lib.exports.filter (·.name != name)}
    reject (missing.compile ext proof) "unresolved external sequent"
  let (_,q) ← lib.compile ext proof
  unless q.links == [(123,"p0e383"),(234,"p0e347"),(350,"Imports.eta")] &&
      q.outputs.size == 1 && q.outputs[0]!.fact.imports == [Reference.eta] do
    throw "incorrect links or transitive assumptions"
  let (_,r) ← Library.standard.compile "tiny" (include_str "refl.art")
  unless r.outputs.size == 1 do throw "unexpected generic export count"
  reject (Library.standard.compile "unresolved" (src ++ openBody ++ "nil\n" ++ openBody ++ "axiom"))
    "unresolved external sequent"

#eval IO.ofExcept controls

namespace Hol2Lean.Missing
-- A premise can use a variable absent from the conclusion. Its witness
-- must be shared between uses, and eliminated only into the proposition.
run_cmd do
  let a := Ty.param "A"
  let x := Term.free ⟨"x",a⟩
  let y := Term.free ⟨"y",a⟩
  let first := Rule.refl y
  let second := Rule.refl x
  let r ← Lean.ofExcept (first.check 1)
  let s ← Lean.ofExcept (second.check 2)
  let last := Rule.proveHyp r s
  let t ← Lean.ofExcept (last.check 3)
  let nodes : Array Node := #[⟨r,first,"refl"⟩,⟨s,second,"refl"⟩,⟨t,last,"proveHyp"⟩]
  elaborateDeclarations (← Lean.ofExcept (nodes.mapM fun n => Render.node n))

example (α : Type u) [Nonempty α] (x : α) : x = x := n3 α x
end Hol2Lean.Missing
