import Hol2Lean.Reference

namespace Hol2Lean.Render

/- No article strings are interpolated as Lean identifiers. A sequent's
   ordering determines both the formal parameters and all call sites. -/
structure Context where
  types : List String
  vars : List Var
  hyps : List Term
  binder : Option Var := none
  discharged : Option Term := none

def context (s : Seq) : Context := ⟨s.params,s.vars,s.hyps,none,none⟩

private def ty (c : Context) : Ty → String
  | .bool => "Prop"
  | .param n =>
    -- A type parameter can disappear in the result of an inference.
    if c.types.contains n then s!"a{c.types.idxOf n}" else "Prop"
  | .fn a b => s!"({ty c a} → {ty c b})"
  | .list a => s!"(List {ty c a})"

private def constant (c : Context) : String → Ty → Check String
  | "=", .fn a _ => return s!"(@Eq {ty c a})"
  | "HOL4.bool.!", .fn (.fn a _) _ => return s!"(@All {ty c a})"
  | "HOL4.bool.T", _ => return "True"
  | "HOL4.min.==>", _ => return "Imp"
  | "HOL4.bool./\\\\", _ => return "And"
  | "HOL4.list.NIL", .list a => return s!"(@List.nil {ty c a})"
  | "HOL4.list.CONS", .fn a _ => return s!"(@List.cons {ty c a})"
  | "HOL4.list.APPEND", .fn (.list a) _ => return s!"(@HAppend.hAppend (List {ty c a}) (List {ty c a}) (List {ty c a}) inferInstance)"
  | "HOL4.list.REVERSE", .fn (.list a) _ => return s!"(@List.reverse {ty c a})"
  | n, _ => throw s!"missing interpretation for {n}"

private def term (c : Context) (depth : Nat) : Term → Check String
  | .bound i _ => do
    unless i < depth do throw "unbound index"
    return s!"_b{depth-i-1}"
  | .free v => do
    if c.binder == some v then return "_x"
    if c.vars.contains v then return s!"_v{c.vars.idxOf v}"
    return s!"(Classical.choice (inferInstance : Nonempty {ty c v.ty}))"
  | .const n a => constant c n a
  | .app f x => return s!"({← term c depth f} {← term c depth x})"
  | .lam a b => return s!"(fun _b{depth} : {ty c a} => {← term c (depth+1) b})"

private def hypothesis (c : Context) (h : Term) : Check String := do
  if c.discharged == some h then return "_h"
  unless c.hyps.contains h do throw "missing hypothesis at call site"
  return s!"_h{c.hyps.idxOf h}"

/-- All type parameters are independent, even when a later substitution
    instantiates one with Prop and another with a large function space. -/
def signature (s : Seq) : Check String := do
  let c := context s
  let mut args := ""
  for i in [:c.types.length] do
    args := args ++ s!" (a{i} : Type _) [Nonempty a{i}]"
  for v in c.vars, i in [:c.vars.length] do
    args := args ++ s!" (_v{i} : {ty c v.ty})"
  for h in c.hyps, i in [:c.hyps.length] do
    args := args ++ s!" (_h{i} : {← term c 0 h})"
  return args ++ " : " ++ (← term c 0 s.goal)

private def call (c : Context) (a : Fact) (σ : Subst := {}) : Check String := do
  let mut args := ""
  for t in a.seq.params do
    args := args ++ s!" {ty c (σ.ty (.param t))} inferInstance"
  for v in a.seq.vars do
    args := args ++ " " ++ (← term c 0 (σ.term (.free v)))
  for h in a.seq.hyps do
    args := args ++ " " ++ (← hypothesis c (σ.term h))
  return s!"(@n{a.line}{args})"

private def reason (n : Node) : Check String := do
  let c := context n.seq
  match n.rule with
  | .external s =>
    let i ← Reference.resolve s
    let proof := if i == 9 then "Imports.i9 (appendNil a0) (appendAssoc a0)"
      else s!"Imports.i{i}" ++ String.join ((List.range c.types.length).map (s!" a{·}"))
    return s!"soundProp (.external ({proof}))"
  | .assume h => return s!"soundProp (.assume {← hypothesis c h})"
  | .refl t => return s!"soundEq (.refl {← term c 0 t})"
  | .betaConv (.app f x) => return s!"sound (.betaConv {← term c 0 f} {← term c 0 x})"
  | .betaConv _ => throw "expected a beta redex"
  | .sym a => return s!"soundEq (.sym {← call c a})"
  | .trans a b => return s!"soundEq (.trans {← call c a} {← call c b})"
  | .eqMp a b => return s!"soundProp (.eqMp {← call c a} {← call c b})"
  | .appThm a b => return s!"let step := Inference.appThm {← call c a} {← call c b}\n  sound step"
  | .absThm v a =>
    let p ← call {c with binder := some v} a
    return s!"sound (.absThm (fun _x => {p}))"
  | .deductAntisym a b =>
    let p ← call {c with discharged := some b.seq.goal} a
    let q ← call {c with discharged := some a.seq.goal} b
    return s!"soundProp (.deductAntisym (fun _h => {p}) (fun _h => {q}))"
  | .subst σ a =>
    -- Apply the polymorphic theorem itself. Kernel conversion checks the
    -- independently rendered instantiated conclusion and every hypothesis.
    return ← call c a σ

def node (n : Node) : Check String := do
  let proof ← reason n
  return s!"-- {n.command} at {n.line}\ntheorem n{n.line}{← signature n.seq} :=\n  {proof}\n"

def output (name : String) (p : Fact) : Check String := do
  let c := context p.seq
  return s!"theorem {name}{← signature p.seq} :=\n  {← call c p}\n"

end Hol2Lean.Render
