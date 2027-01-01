import Hol2Lean.Reference

namespace Hol2Lean.Render

/-- The trusted Lean side supplies names, type schemes, and any shared
    parameters. Article text never supplies Lean source code. Type arguments
    to a declared constant follow their first occurrence in its scheme. -/
structure Interpretation where
  operators : List (String × Nat × String) := []
  constants : List (String × Ty × String) := []
  binders : String := ""
  arguments : String := ""
  literals : List Term := []

def Interpretation.vocabulary (i : Interpretation) : Vocabulary where
  operators := i.operators.map fun (n,k,_) => (n,k)
  constants := i.constants.map fun (n,t,_) => (n,t)

/- No article strings are interpolated as Lean identifiers. A sequent's
   ordering determines both the formal parameters and all call sites. -/
structure Context where
  types : List String
  vars : List Var
  hyps : List Term
  binder : Option Var := none
  discharged : Option Term := none
  stem : String := "n"
  definitions : Bool := false
  interp : Interpretation := {}

def context (s : Seq) : Context := {types := s.params, vars := s.vars, hyps := s.hyps}

def ty (c : Context) : Ty → Check String
  | .bool => return "Prop"
  | .nat => return "Nat"
  | .param n =>
    -- A type parameter can disappear in the result of an inference.
    return if c.types.contains n then s!"a{c.types.idxOf n}" else "Prop"
  | .fn a b => return s!"({← ty c a} → {← ty c b})"
  | .list a => return s!"(List {← ty c a})"
  | .named n => do
    let some (0,name) := c.interp.operators.lookup n | throw s!"missing type interpretation: {n}"
    return name
  | .binary n a b => do
    match c.interp.operators.lookup n with
    | some (1,name) => return s!"({name} {← ty c a})"
    | some (2,name) => return s!"({name} {← ty c a} {← ty c b})"
    | _ => throw s!"missing type interpretation: {n}"
  | .ternary n a b d => do
    let some (3,name) := c.interp.operators.lookup n | throw s!"missing type interpretation: {n}"
    return s!"({name} {← ty c a} {← ty c b} {← ty c d})"

private def constant (c : Context) : String → Ty → Check String
  | "=", .fn a _ => return s!"(@Eq {← ty c a})"
  | "select", .fn _ a => return s!"(@Classical.epsilon {← ty c a} inferInstance)"
  | "Number.Natural.zero", _ => return "Nat.zero"
  | "Number.Natural.suc", _ => return "Nat.succ"
  | "HOL4.bool.!", .fn (.fn a _) _ => return s!"(@All {← ty c a})"
  | "HOL4.bool.T", _ => return "True"
  | "HOL4.min.==>", _ => return "Imp"
  | "HOL4.bool./\\\\", _ => return "And"
  | "HOL4.list.NIL", .list a => return s!"(@List.nil {← ty c a})"
  | "HOL4.list.CONS", .fn a _ => return s!"(@List.cons {← ty c a})"
  | "HOL4.list.APPEND", .fn (.list a) _ => return s!"(@HAppend.hAppend (List {← ty c a}) (List {← ty c a}) (List {← ty c a}) inferInstance)"
  | "HOL4.list.REVERSE", .fn (.list a) _ => return s!"(@List.reverse {← ty c a})"
  | n, _ => throw s!"missing interpretation for {n}"

def term (c : Context) (depth : Nat) : Term → Check String
  | .bound i _ => do
    unless i < depth do throw "unbound index"
    return s!"_b{depth-i-1}"
  | .free v => do
    if c.binder == some v then return "_x"
    if c.vars.contains v then return s!"_v{c.vars.idxOf v}"
    throw "unbound free variable in proof"
  | .const n a => constant c n a
  | .declared n scheme a => do
    let some (expected,name) := c.interp.constants.lookup n
      | throw s!"missing constant interpretation: {n}"
    unless scheme == expected do throw s!"wrong type scheme for {n}"
    let args ← (← scheme.instanceArgs a).mapM (ty c)
    -- A name ending in ! also takes a nonemptiness instance per type argument.
    let inst := if name.endsWith "!" then " inferInstance" else ""
    return s!"(@{(name.dropEndWhile '!').toString}{String.join (args.map (" " ++ · ++ inst))})"
  | .defined i args _ => do
    let actual ← args.mapM fun a => return s!" {← ty c a} inferInstance"
    return s!"(@d{i}{c.interp.arguments}{String.join actual})"
  | t@(.app f x) => do
    if let .declared .. := f then
      if let some k := c.interp.literals.idxOf? t then return s!"otLiteral{k}"
    return s!"({← term c depth f} {← term c depth x})"
  | .lam a b => return s!"(fun _b{depth} : {← ty c a} => {← term c (depth+1) b})"

private def hypothesis (c : Context) (h : Term) : Check String := do
  if c.definitions then return "rfl"
  if c.discharged == some h then return "_h"
  unless c.hyps.contains h do throw "missing hypothesis at call site"
  return s!"_h{c.hyps.idxOf h}"

/-- All type parameters are independent, even when a later substitution
    instantiates one with Prop and another with a large function space. -/
private def typeBinders (c : Context) : String :=
  c.interp.binders ++
    String.join ((List.range c.types.length).map fun i => s!" (a{i} : Type _) [Nonempty a{i}]")

def definition (d : Definition) (interp : Interpretation := {}) : Check String := do
  let c : Context := {types := d.body.ty.vars, vars := [], hyps := [], interp}
  return s!"noncomputable def d{d.id}{typeBinders c} : {← ty c d.body.ty} :=\n  {← term c 0 d.body}\n"

/-- Share large, closed literal expressions. Emit the full interpretation
    of each once, with no free parameters and no other abbreviations. -/
def literalDefinitions (i : Interpretation) : Check (Array String) := do
  let c : Context := {types := [], vars := [], hyps := [], interp := {i with literals := []}}
  let mut declarations := #[]
  for t in i.literals, k in [0:i.literals.length] do
    unless t.freeVars.isEmpty && t.params.isEmpty && t.typed [] do
      throw "expected a closed monomorphic literal"
    declarations := declarations.push
      s!"noncomputable def otLiteral{k} : {← ty c t.ty} := {← term c 0 t}"
  return declarations

def signature (s : Seq) (interp : Interpretation := {}) : Check String := do
  let c := {context s with interp}
  let mut args := typeBinders c
  for v in c.vars, i in [:c.vars.length] do
    args := args ++ s!" (_v{i} : {← ty c v.ty})"
  for h in c.hyps, i in [:c.hyps.length] do
    args := args ++ s!" (_h{i} : {← term c 0 h})"
  return args ++ " : " ++ (← term c 0 s.goal)

def invoke (c : Context) (name : String) (s : Seq) (σ : Subst := {}) : Check String := do
  let mut args := c.interp.arguments
  for t in s.params do
    args := args ++ s!" {← ty c (σ.ty (.param t))} inferInstance"
  for v in s.vars do
    args := args ++ " " ++ (← term c 0 (σ.term (.free v)))
  for h in s.hyps do
    args := args ++ " " ++ (← hypothesis c (σ.term h))
  return s!"(@{name}{args})"

private def call (c : Context) (a : Fact) (σ : Subst := {}) : Check String :=
  invoke c s!"{c.stem}{a.line}" a.seq σ

def listImport (s : Seq) : Check String := do
  let i ← Reference.resolve s
  if i == 9 then return "Imports.i9 (appendNil a0) (appendAssoc a0)"
  return s!"Imports.i{i}" ++ String.join ((List.range s.params.length).map (s!" a{·}"))

private def reason (c : Context) (n : Node) (resolve : Seq → Check String) : Check String := do
  match n.rule with
  | .external s => return s!"soundProp (.external ({← resolve s}))"
  | .defineConst _ => return "rfl"
  | .defineConstList ds a => call {c with definitions := true} a (definitionsSubst ds)
  | .proveHyp a b =>
    let q ← call {c with discharged := some a.seq.goal} b
    return s!"let _h := {← call c a}\n  {q}"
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

def node (n : Node) (stem := "n") (resolve := listImport)
    (interp : Interpretation := {}) : Check String := do
  let c := {context n.seq with stem, interp}
  -- The middle term of transitivity, for example, can mention variables
  -- absent from the conclusion. Eliminate their nonemptiness into Prop.
  let hidden := match n.rule with
    | .subst .. | .absThm .. | .defineConstList .. => []
    | _ => (n.rule.parents.flatMap (·.seq.vars)).eraseDups.filter (!c.vars.contains ·)
  let mut proof ← reason {c with vars := c.vars ++ hidden} n resolve
  for v in hidden.reverse do
    let i := c.vars.length + hidden.idxOf v
    proof := s!"Nonempty.elim (inferInstance : Nonempty {← ty c v.ty}) (fun _v{i} =>\n    {proof.replace "\n" "\n  "})"
  return s!"-- {n.command} at {n.line}\ntheorem {stem}{n.line}{← signature n.seq interp} :=\n  {proof}\n"

def output (name : String) (p : Fact) (stem := "n") (interp : Interpretation := {}) :
    Check String := do
  let c := {context p.seq with stem, interp}
  return s!"theorem {name}{← signature p.seq interp} :=\n  {← call c p}\n"

end Hol2Lean.Render
