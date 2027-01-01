import Hol2Lean.Model

namespace Hol2Lean
open scoped SourceNames

/-- Each theorem object carries its exact source obligations. The proof field
    is erased at runtime, even when a dictionary object is reused. -/
structure Fact where
  line : Nat
  seq : Seq
  imports : List Seq
  valid : Proves imports seq

def givenFact (line : Nat) (s : Seq) : Fact :=
  ⟨line, s, [s], fun _ h => h s List.mem_cons_self⟩

instance : Inhabited Fact := ⟨givenFact 0 default⟩

private def union {α : Type} [DecidableEq α] (xs ys : List α) := (xs ++ ys).eraseDups

private theorem left {α : Type} [DecidableEq α] {xs : List α} (ys : List α)
    {x : α} (h : x ∈ xs) : x ∈ union xs ys :=
  List.mem_eraseDups.mpr (List.mem_append_left ys h)

private theorem right {α : Type} [DecidableEq α] (xs : List α) {ys : List α}
    {x : α} (h : x ∈ ys) : x ∈ union xs ys :=
  List.mem_eraseDups.mpr (List.mem_append_right xs h)

private def without (hs : List Term) (p : Term) := hs.filter (· != p)

private theorem restore {M : Model} {w : M.World} {p : Term} {hs : List Term}
    (h : M.AllAt w (without hs p)) (hp : M.TrueAt w p) : M.AllAt w hs :=
  fun t ht => if e : t = p then e.symm ▸ hp
    else h t (List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr e⟩)

private def boolean (p : Term) := p.typed [] && p.ty == .bool

private def equality (line : Nat) (Γ : List Seq) (hs : List Term) (x y : Term)
    (pr : ∀ M : Model, Inputs M Γ → ∀ w, M.AllAt w hs → M.val w x = M.val w y) :
    Check Fact :=
  if h : (x.eq y).typed [] then
    .ok ⟨line, ⟨hs,x.eq y⟩, Γ, fun M i w H => (M.eq w x y h).mpr (pr M i w H)⟩
  else .error "expected well-typed equality"

private structure Equation (a : Fact) where
  lhs : Term
  rhs : Term
  valid : ∀ M : Model, Inputs M a.imports → ∀ w, M.AllAt w a.seq.hyps →
    M.val w lhs = M.val w rhs

private def equation (a : Fact) : Check (Equation a) := do
  let (x,y) ← a.seq.goal.sides
  if e : a.seq.goal = x.eq y then
    if h : (x.eq y).typed [] then
      return ⟨x,y, fun M i w H =>
        (M.eq w x y h).mp ((congrArg (M.TrueAt w) e).mp (a.valid M i w H))⟩
  throw "expected well-typed equality theorem"

private theorem underSubst (a : Fact) (σ : Subst) (ht : σ.typed)
    (hs : (a.seq.goal :: a.seq.hyps).all (Term.typed [])) :
    Proves a.imports ⟨(a.seq.hyps.map σ.term).eraseDups, σ.term a.seq.goal⟩ :=
  fun M i w H => (congrArg M.holds (M.substitution w σ a.seq.goal ht
    (List.all_eq_true.mp hs _ List.mem_cons_self))).mp
      (a.valid M i (M.reindex w σ) fun t h =>
        (congrArg M.holds (M.substitution w σ t ht
          (List.all_eq_true.mp hs t (List.mem_cons_of_mem _ h)))).mpr
            (H (σ.term t) (List.mem_eraseDups.mpr (List.mem_map_of_mem h))))

private theorem underBinder (v : Var) (a : Fact) (e : Equation a)
    (hx : e.lhs.typed []) (hy : e.rhs.typed [])
    (safe : a.seq.hyps.all (fun t => t.typed [] && !(t.freeVars.contains v))) :
    ∀ M : Model, Inputs M a.imports → ∀ w, M.AllAt w a.seq.hyps →
      M.val w (e.lhs.abstractVar v) = M.val w (e.rhs.abstractVar v) :=
  fun M i w H => (M.abstraction w v e.lhs hx).trans
    ((M.ext w v.ty _ _ fun x dx =>
      e.valid M i (M.update w v x) fun t ht =>
        let flags := Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe t ht)
        let fresh : v ∉ t.freeVars := fun h =>
          (Bool.not_eq_true _).mpr (Bool.not_eq_true' _ ▸ flags.2) (List.contains_iff_mem.mpr h)
        (congrArg M.holds (M.unchanged w v x t dx flags.1 fresh)).mpr (H t ht)).trans
      (M.abstraction w v e.rhs hy).symm)

abbrev Defs := List (Var × Definition)

def definitionsSubst (ds : Defs) : Subst :=
  {terms := ds.map fun (v,d) => (v,d.lhs)}

private def validateBody (d : Definition) : Check Unit := do
  unless d.body.freeVars.isEmpty do throw "expected closed constant definition"
  unless d.body.params.all d.body.ty.vars.contains do throw "extra type variables in definition"

/-- The simultaneous rule is substitution followed by discharge of the
    instantiated equations. Every such equation evaluates by reflexivity. -/
private def defineList (line : Nat) (ds : Defs) (p : Fact) : Check Fact := do
  for (_,d) in ds do validateBody d
  let σ := definitionsSubst ds
  if ht : σ.typed then
    if hp : (p.seq.goal :: p.seq.hyps).all (Term.typed []) then
      let hs := (p.seq.hyps.map σ.term).eraseDups
      if he : hs.all (fun t => t.typed [] && ds.any (fun e => t == e.2.lhs.eq e.2.body)) then
        return ⟨line, ⟨[],σ.term p.seq.goal⟩, p.imports, fun M i w _ =>
          underSubst p σ ht hp M i w fun t h =>
            let ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp he t h)
            (List.any_eq_true.mp ok.2).elim fun e witness =>
              let eq := eq_of_beq witness.2
              (congrArg (M.TrueAt w) eq).mpr
                ((M.eq w e.2.lhs e.2.body (eq ▸ ok.1)).mpr rfl)⟩
  throw "invalid simultaneous constant definition"

inductive Rule where
  | external (s : Seq)
  | defineConst (d : Definition)
  | defineConstList (ds : Defs) (a : Fact)
  | proveHyp (a b : Fact)
  | assume (p : Term)
  | refl (t : Term)
  | betaConv (t : Term)
  | sym (a : Fact)
  | trans (a b : Fact)
  | appThm (a b : Fact)
  | absThm (v : Var) (a : Fact)
  | eqMp (a b : Fact)
  | deductAntisym (a b : Fact)
  | subst (σ : Subst) (a : Fact)
  deriving Inhabited

def Rule.parents : Rule → List Fact
  | .sym a | .absThm _ a | .subst _ a | .defineConstList _ a => [a]
  | .trans a b | .appThm a b | .eqMp a b | .deductAntisym a b | .proveHyp a b => [a,b]
  | _ => []

/-- This is both the rule checker used by the VM and a construction of
    semantic evidence. No inference has access to an arbitrary theorem table. -/
def Rule.check (r : Rule) (line : Nat) : Check Fact := do
  match r with
  | .external s =>
    unless s.typed do throw "expected boolean sequent"
    return givenFact line s
  | .defineConst d =>
    validateBody d
    equality line [] [] d.lhs d.body (fun _ _ _ _ => rfl)
  | .defineConstList ds a => defineList line ds a
  | .proveHyp a b =>
    let remaining := without b.seq.hyps a.seq.goal
    return ⟨line, ⟨union a.seq.hyps remaining, b.seq.goal⟩, union a.imports b.imports,
      fun M i w H =>
        let ha := a.valid M (fun t ht => i t (left _ ht)) w (fun t ht => H t (left _ ht))
        b.valid M (fun t ht => i t (right _ ht)) w
          (restore (fun t ht => H t (right _ ht)) ha)⟩
  | .assume p =>
    unless boolean p do throw "expected boolean assumption"
    return ⟨line, ⟨[p],p⟩, [], fun _ _ _ H => H p List.mem_cons_self⟩
  | .refl t => equality line [] [] t t (fun _ _ _ _ => rfl)
  | .betaConv t =>
    let .app (.lam a b) x := t | throw "expected a beta redex"
    if h : (Term.app (.lam a b) x).typed [] then
      equality line [] [] (.app (.lam a b) x) (Term.openAt x 0 b)
        (fun M _ w _ => M.beta w a b x h)
    else throw "expected well-typed redex"
  | .sym a =>
    let e ← equation a
    equality line a.imports a.seq.hyps e.rhs e.lhs (fun M i w H => (e.valid M i w H).symm)
  | .absThm v a =>
    let e ← equation a
    if hx : e.lhs.typed [] then
      if hy : e.rhs.typed [] then
        if hf : a.seq.hyps.all (fun t => t.typed [] && !(t.freeVars.contains v)) then
          return ← equality line a.imports a.seq.hyps (e.lhs.abstractVar v) (e.rhs.abstractVar v)
            (underBinder v a e hx hy hf)
    throw "expected binder not free in a hypothesis"
  | .subst σ a =>
    if h : σ.typed then
      if ht : (a.seq.goal :: a.seq.hyps).all (Term.typed []) then
        return ⟨line, ⟨(a.seq.hyps.map σ.term).eraseDups, σ.term a.seq.goal⟩,
                a.imports, underSubst a σ h ht⟩
    throw "expected well-typed substitution"
  | .deductAntisym a b =>
    let p := a.seq.goal
    let q := b.seq.goal
    let l := without a.seq.hyps q
    let r := without b.seq.hyps p
    if hp : boolean p then
      if hq : boolean q then
        let u := Bool.and_eq_true_iff.mp hp
        let v := Bool.and_eq_true_iff.mp hq
        return ← equality line (union a.imports b.imports) (union l r) p q fun M i w H =>
          M.boolExt w p q (eq_of_beq u.2) (eq_of_beq v.2) u.1 v.1
            ⟨fun h => b.valid M (fun t ht => i t (right _ ht)) w
                (restore (fun t ht => H t (right _ ht)) h),
             fun h => a.valid M (fun t ht => i t (left _ ht)) w
                (restore (fun t ht => H t (left _ ht)) h)⟩
    throw "expected boolean conclusions"
  | .eqMp a b =>
    let e ← equation a
    if h : e.lhs = b.seq.goal then
      return ⟨line, ⟨union a.seq.hyps b.seq.hyps,e.rhs⟩, union a.imports b.imports,
        fun M i w H =>
          let eq := e.valid M (fun t ht => i t (left _ ht)) w (fun t ht => H t (left _ ht))
          let arg := b.valid M (fun t ht => i t (right _ ht)) w (fun t ht => H t (right _ ht))
          (congrArg M.holds ((congrArg (M.val w) h.symm).trans eq)).mp arg⟩
    throw "expected left side matching premise"
  | .trans a b =>
    let e ← equation a
    let d ← equation b
    if h : e.rhs = d.lhs then
      return ← equality line (union a.imports b.imports) (union a.seq.hyps b.seq.hyps)
        e.lhs d.rhs fun M i w H =>
          let f := e.valid M (fun t ht => i t (left _ ht)) w (fun t ht => H t (left _ ht))
          let g := d.valid M (fun t ht => i t (right _ ht)) w (fun t ht => H t (right _ ht))
          (f.trans (congrArg (M.val w) h)).trans g
    throw "expected matching middle terms"
  | .appThm a b =>
    let e ← equation a
    let d ← equation b
    if h : (Term.app e.lhs d.lhs).typed [] then
      if k : (Term.app e.rhs d.rhs).typed [] then
        return ← equality line (union a.imports b.imports) (union a.seq.hyps b.seq.hyps)
          (.app e.lhs d.lhs) (.app e.rhs d.rhs) fun M i w H =>
            let f := e.valid M (fun t ht => i t (left _ ht)) w (fun t ht => H t (left _ ht))
            let g := d.valid M (fun t ht => i t (right _ ht)) w (fun t ht => H t (right _ ht))
            (M.application w _ _ h).trans ((congr (congrArg M.apply f) g).trans
              (M.application w _ _ k).symm)
    throw "expected application with matching argument type"

end Hol2Lean
