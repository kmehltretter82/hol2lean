import Hol2Lean.Statements

/- A mapping is checked against proofs about the actual table. The report
   is derived from these checks and never used as evidence for a theorem. -/
namespace Hol2Lean.Alignment
open Lean Elab Command Statements

structure Article where
  label : String
  source : Statements.Export
  space : Name
  excluded : List String := []

structure Evidence where
  fact : String
  goal : Hol2Lean.Term
  proved : Bool

/-- A law can concern a family, e.g. injectivity of CONS and induction
    for both constructors. Require every law and cover every symbol. -/
inductive Rule where
  | datatype (symbols laws : List String)
  | specification (symbol : String) (laws : List String)
  | equation (symbol law : String)
  | primitive (symbol reason : String)
  | parameter (symbol reason : String)
  | arbitrary (symbol reason : String)

def Rule.symbols : Rule → List String
  | .datatype ns _ => ns
  | .specification n _ | .equation n _ | .primitive n _ | .parameter n _ | .arbitrary n _ => [n]

def Rule.kind : Rule → String
  | .datatype .. => "datatype"
  | .specification .. => "specification"
  | .equation .. => "equation"
  | .primitive .. => "primitive"
  | .parameter .. => "parameter"
  | .arbitrary .. => "arbitrary"

def Rule.laws : Rule → List String
  | .datatype _ fs | .specification _ fs => fs
  | .equation _ f => [f]
  | _ => []

def Rule.reason : Rule → String
  | .primitive _ s | .parameter _ s | .arbitrary _ s => s
  | _ => ""

/-- Ordinary defining equations are discovered from their left sides.
    Explicit requirements take precedence even when equations exist. -/
def validate (r : Rule) (facts : List Evidence) : Check Unit := do
  let ns := r.symbols
  if ns.isEmpty || !ns.Nodup then throw "invalid group of mapped symbols"
  match r with
  | .primitive n why | .parameter n why | .arbitrary n why =>
    if why.trimAscii.isEmpty then throw s!"missing justification for {n}"
    return
  | _ => pure ()
  if r.laws.isEmpty || !r.laws.Nodup then throw s!"invalid obligations for {ns}"
  let mut covered := []
  for f in r.laws do
    let some e := facts.find? (·.fact == f) | throw s!"missing obligation {f} for {ns}"
    unless e.proved do throw s!"unproved obligation {f} for {ns}"
    let used := ns.filter (fun n => mentions n e.goal)
    if used.isEmpty then throw s!"{f} does not mention {ns}"
    if let .equation n _ := r then
      unless (heads e.goal).contains n do throw s!"{f} has no equation for {n}"
    covered := used ++ covered
  for n in ns do
    unless covered.contains n do throw s!"no evidence for {n}"

/-- Check the exact source, table and theorem status. A statement with
    only a translation certificate is visible but cannot justify a mapping. -/
def inspect (T : Table) (a : Article) : CommandElabM (List Evidence × Json) := do
  let all ← ofExcept (a.source.read T)
  unless (all.map Prod.fst).Nodup && a.excluded.Nodup do throwError "duplicate fact in {a.label}"
  for n in a.excluded do
    unless all.any (·.1 == n) do throwError "unknown exclusion {n}"
  let mut facts := #[]
  let mut proved := #[]
  let mut outstanding := #[]
  for (n,s) in all do
    if a.excluded.contains n then continue
    let d := a.space ++ n.toName
    let src := d ++ `source
    let .defnInfo orig ← getConstInfo src | throwError "missing source for {d}"
    unless s.hyps.isEmpty && orig.value == toExpr s.goal do throwError "source mismatch for {d}"
    let args := #[T.ref `ops, T.ref `table, mkConst src]
    let .thmInfo m ← getConstInfo (d ++ `means) | throwError "missing certificate for {d}"
    let claim := if T.model.isSome && m.type.isForall then m.type.bindingBody! else m.type
    unless m.type == T.forallModel claim && claim.getAppFn == mkConst ``Meaning.Means &&
        claim.getAppArgs.take 3 == args do
      throwError "wrong translation certificate for {d}"
    let h := d ++ `holds
    let ok := (← getEnv).contains h
    if ok then
      let .thmInfo proof ← getConstInfo h | throwError "expected a theorem for {h}"
      unless proof.type == T.forallModel (mkAppN (mkConst ``Meaning.Holds) args) do throwError "wrong proof for {h}"
      proved := proved.push (n, toJson (← checkedAxioms h))
    else
      discard <| checkedAxioms m.name
      outstanding := outstanding.push n
    facts := facts.push (Evidence.mk n s.goal ok)
  return (facts.toList, Json.mkObj [
    ("article", toJson a.label), ("namespace", toJson a.space.toString),
    ("exported", toJson all.length), ("proved", toJson proved.size),
    ("axiomsByFact", Json.mkObj proved.toList), ("outstanding", toJson outstanding),
    ("excluded", toJson a.excluded)])

private def value (T : Table) (k : Nat) : CommandElabM Expr := do
  let d ← getConstInfo (T.space ++ .mkSimple s!"d{k}")
  return mkConst d.name (d.levelParams.map fun _ => .zero)

/-- Table indices are local to each module. Check them against the
    compiled constants before using them to compare their meanings. -/
def checkSlots (T : Table) : CommandElabM Unit := do
  for t in T.constants, k in [:T.constants.length] do
    let c ← getConstInfo (T.space ++ .mkSimple s!"c{k}")
    let body := if T.model.isSome && c.value!.isLambda then c.value!.bindingBody! else c.value!
    let args := body.getAppArgs
    unless args.size == 4 && args[1]? == some (toExpr (nameOf t)) && args[2]? == some (toExpr t.ty) do
      throwError "mismatched table slot {k} for {nameOf t} in {T.space}"

private def targetName : Expr → String
  | .lam _ _ body _ => targetName body
  | e => (e.getAppFn.constName?.map Name.toString).getD (toString e)

/-- Use the kernel to compare polymorphic values, including all of their
    type and Nonempty parameters at the universe used by Meaning. -/
def agree (T : Table) (k : Nat) (U : Table) (j : Nat) (project : Option Name := none) :
    CommandElabM Unit := do
  let a ← value T k
  let b ← value U j
  -- Compare families via one projection shared by every imported symbol.
  -- A closed client instead supplies a single instance of the provider model.
  let b ← match U.model, T.model, project with
    | none, _, _ => pure (T.lambda b)
    | some u, some t, _ => do
      if t == u then pure b
      else
        let some p := project | throwError "expected a projection from {t} to {u}"
        pure (T.lambda (mkApp b (mkApp (mkConst p) (mkBVar 0))))
    | some u, none, some p => do
      let info ← getConstInfo p
      unless info.type == mkConst u do throwError "expected {p} to supply a closed {u}"
      discard <| checkedAxioms p
      pure (mkApp b (mkConst p))
    | some u, none, none => throwError "expected a closed interpretation of {u}"
  let type ← liftTermElabM <| Meta.mkEq a b
  let proof ← liftTermElabM <| Meta.mkEqRefl a
  let space ← getCurrNamespace
  liftCoreM <| withOptions (·.setBool `Elab.async false) <| addDecl (.thmDecl {
    name := space ++ U.space ++ .mkSimple s!"agree{k}", levelParams := [], type, value := proof })

/-- Only use proved statements to infer equations. Missing evidence is
    an error, even if an excluded internal definition mentions the symbol. -/
def equations (n : String) (facts : List Evidence) : Check (List String) := do
  let laws := facts.filter fun e => e.proved && (heads e.goal).contains n
  if laws.isEmpty then throw s!"no definition of {n}"
  return laws.map (·.fact)

structure Generated where
  datatypes : List String := []
  constants : List String := []
  deriving ToJson

/-- Embed the deterministic audit in the module so a separate reporting
    command also works after a cached build. Imports reference their own
    audits and must agree by definitional equality with every provider. -/
def audit (T : Table) (articles : List Article) (rules : List Rule)
    (providers : List Table := []) (generated : Generated := {}) (project : Option Name := none)
    (instances : List (Name × Name) := []) :
    CommandElabM Unit := do
  let results ← articles.mapM (inspect T)
  let facts := results.flatMap Prod.fst
  unless (facts.map (·.fact)).Nodup do throwError "ambiguous fact names in {T.space}"
  unless (rules.flatMap Rule.symbols).Nodup do throwError "duplicate mapping in {T.space}"
  let names := T.constants.map nameOf
  for r in rules do
    if let .parameter n _ := r then
      if T.model.isNone then throwError "parameter {n} in a closed table"
    for n in r.symbols do
      unless names.contains n do throwError "unknown mapped constant {n}"
    ofExcept (validate r facts)
  checkSlots T
  -- A closed client may use several families. Choose one checked instance
  -- per model type, shared by every symbol and every provider of that type.
  unless instances.isEmpty do
    unless T.model.isNone && (instances.map Prod.fst).Nodup do
      throwError "expected distinct provider models for a closed table"
    for (model, _) in instances do
      unless providers.any (fun U => U.model == some model) do
        throwError "no provider for model {model}"
  for U in providers do
    discard <| getConstInfo (U.space ++ `coverage)
    checkSlots U
  let mut mappings := #[]
  for t in T.constants, k in [:T.constants.length] do
    let n := nameOf t
    let mut imports := #[]
    for U in providers do
      if let some j := U.constants.findIdx? (fun u => nameOf u == n) then
        unless t.ty == U.constants[j]!.ty do throwError "changed type scheme of {n}"
        let instanceName := (U.model.bind (fun model => instances.lookup model)) <|> project
        try agree T k U j instanceName
        catch e => throwError "library mismatch for {n}: {e.toMessageData}"
        imports := imports.push U.space.toString
    let (kind, laws, reason) ←
      if let some r := rules.find? (fun r => r.symbols.contains n) then
        pure (r.kind, r.laws, r.reason)
      else if !imports.isEmpty then pure ("import", [], "")
      else pure ("equation", ← ofExcept (equations n facts), "")
    let decl := T.space ++ .mkSimple s!"d{k}"
    let target := targetName (← getConstInfo decl).value!
    mappings := mappings.push (n, Json.mkObj [
      ("target", toJson target),
      ("kind", toJson kind), ("declaration", toJson decl.toString),
      ("laws", toJson laws), ("providers", toJson imports), ("reason", toJson reason)])
  let parameter := T.model.elim [] fun n => [("modelParameter", toJson n.toString)]
  let projection := project.elim [] fun n =>
    [(if T.model.isSome then "modelProjection" else "modelInstance", toJson n.toString)]
  let overrides := if instances.isEmpty then [] else
    [("providerInstances", Json.mkObj (instances.map fun (m,p) => (m.toString,toJson p.toString)))]
  let report := Json.mkObj <| parameter ++ projection ++ overrides ++ [
    ("table", toJson T.space.toString), ("generated", toJson generated),
    ("articles", toJson (results.map Prod.snd)), ("mappings", Json.mkObj mappings.toList)]
  liftCoreM <| addDecl (.defnDecl {
    name := T.space ++ `coverage, levelParams := [], type := mkConst ``String,
    value := toExpr report.compress, hints := .opaque, safety := .safe })

def common : List Rule := [
  .primitive "=" "HOL equality is Lean equality",
  .primitive "HOL4.min.==>" "HOL implication is Lean implication",
  .specification "HOL4.min.@" ["bool_SELECT_AX"],
  .datatype ["HOL4.num.0", "HOL4.num.SUC"] ["num_NOT_SUC", "num_INV_SUC", "num_INDUCTION"],
  .datatype ["HOL4.list.NIL", "HOL4.list.CONS"] ["list_NOT_NIL_CONS", "list_list_11", "list_list_INDUCT"],
  .datatype ["HOL4.option.NONE", "HOL4.option.SOME"]
    ["option_NOT_NONE_SOME", "option_SOME_11", "option_option_induction"],
  .datatype ["HOL4.pair.,"] ["pair_FST", "pair_SND", "pair_PAIR", "pair_CLOSED_PAIR_EQ"]]

end Hol2Lean.Alignment
