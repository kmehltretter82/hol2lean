import Hol2Lean.Model
import Hol2Lean.Imports

/- An independent, typed semantics for rendering. Type parameters range over
   small Lean types here. The replay itself remains universe-polymorphic. -/
namespace Hol2Lean.Bridge

structure Operators where
  named : String → Type
  binary : String → Type → Type → Type
  ternary : String → Type → Type → Type → Type
  inhabited : ∀ n, Nonempty (named n)
  combine : ∀ n a b, Nonempty a → Nonempty b → Nonempty (binary n a b)
  combine3 : ∀ n a b c, Nonempty a → Nonempty b → Nonempty c → Nonempty (ternary n a b c)

def Den (δ : String → Type) (ops : Operators) : Ty → Type
  | .param n => δ n
  | .bool => Prop
  | .nat => Nat
  | .named n => ops.named n
  | .binary n a b => ops.binary n (Den δ ops a) (Den δ ops b)
  | .ternary n a b c => ops.ternary n (Den δ ops a) (Den δ ops b) (Den δ ops c)
  | .fn a b => Den δ ops a → Den δ ops b
  | .list a => List (Den δ ops a)

structure Valuation where
  types : String → Type
  inhabited : ∀ n, Nonempty (types n)
  ops : Operators
  free : (v : Var) → Den types ops v.ty
  select : (a : Ty) → (Den types ops a → Prop) → Den types ops a

abbrev Valuation.den (v : Valuation) := Den v.types v.ops

inductive Primitive : Ty → Type where
  | eq (a) : Primitive (.fn a (.fn a .bool))
  | select (a) : Primitive (.fn (.fn a .bool) a)
  | top : Primitive .bool
  | zero : Primitive .nat
  | succ : Primitive (.fn .nat .nat)
  | all (a) : Primitive (.fn (.fn a .bool) .bool)
  | conj : Primitive (.fn .bool (.fn .bool .bool))
  | imp : Primitive (.fn .bool (.fn .bool .bool))
  | nil (a) : Primitive (.list a)
  | cons (a) : Primitive (.fn a (.fn (.list a) (.list a)))
  | append (a) : Primitive (.fn (.list a) (.fn (.list a) (.list a)))
  | reverse (a) : Primitive (.fn (.list a) (.list a))

def Primitive.name {a : Ty} : Primitive a → String
  | .eq _ => "="
  | .select _ => "select"
  | .top => "HOL4.bool.T"
  | .zero => "Number.Natural.zero"
  | .succ => "Number.Natural.suc"
  | .all _ => "HOL4.bool.!"
  | .conj => "HOL4.bool./\\\\"
  | .imp => "HOL4.min.==>"
  | .nil _ => "HOL4.list.NIL"
  | .cons _ => "HOL4.list.CONS"
  | .append _ => "HOL4.list.APPEND"
  | .reverse _ => "HOL4.list.REVERSE"

def Primitive.value (v : Valuation) {a : Ty} : Primitive a → v.den a
  | .eq t => @Eq (v.den t)
  | .select t => v.select t
  | .top => True
  | .zero => Nat.zero
  | .succ => Nat.succ
  | .all t => @All (v.den t)
  | .conj => And
  | .imp => Imp
  | .nil _ => []
  | .cons _ => List.cons
  | .append t => @List.append (v.den t)
  | .reverse _ => List.reverse

/-- Conditions on the interpretation of atoms and the operations of the
    abstract algebra. No assumption here concerns a compound source term. -/
structure Realization (M : Model) (w : M.World) (v : Valuation) where
  encode : (a : Ty) → v.den a → M.Value
  holds : ∀ p : Prop, M.holds (encode .bool p) ↔ p
  free : ∀ x, M.free w x = encode x.ty (v.free x)
  atom : ∀ {a} (c : Primitive a), M.symbol w c.name a = encode a (c.value v)
  app : ∀ a b f x, M.apply (encode (.fn a b) f) (encode a x) = encode b (f x)
  lam : ∀ a b (f : v.den a → v.den b) (g : M.Value → M.Value),
    (∀ x, g (encode a x) = encode b (f x)) → M.lambda w a g = encode (.fn a b) f

def Env (v : Valuation) : List Ty → Type
  | [] => Unit
  | a :: Γ => v.den a × Env v Γ

inductive Index : List Ty → Ty → Type where
  | here : Index (a :: Γ) a
  | there (i : Index Γ a) : Index (b :: Γ) a

def Index.pos {Γ : List Ty} {a : Ty} : Index Γ a → Nat
  | .here => 0
  | .there i => i.pos + 1

def Index.get {Γ : List Ty} {a : Ty} (v : Valuation) : Index Γ a → Env v Γ → v.den a
  | .here, e => e.1
  | .there i, e => i.get v e.2

inductive Code : List Ty → Ty → Type where
  | atom (c : Primitive a) : Code Γ a
  | free (x : Var) : Code Γ x.ty
  | bound (i : Index Γ a) : Code Γ a
  | app (f : Code Γ (.fn a b)) (x : Code Γ a) : Code Γ b
  | lam (a : Ty) (body : Code (a :: Γ) b) : Code Γ (.fn a b)
  | defined (i : Nat) (args : List Ty) (body : Code Γ a) : Code Γ a

def Code.source {Γ : List Ty} {a : Ty} : Code Γ a → Term
  | .atom c => .const c.name a
  | .free x => .free x
  | .bound i => .bound i.pos a
  | .app f x => .app f.source x.source
  | .lam t body => .lam t body.source
  | .defined i args body => .defined i args body.source

def Code.value {Γ : List Ty} {a : Ty} (v : Valuation) : Code Γ a → Env v Γ → v.den a
  | .atom c, _ => c.value v
  | .free x, _ => v.free x
  | .bound i, e => i.get v e
  | .app f x, e => f.value v e (x.value v e)
  | .lam _ body, e => fun x => body.value v (x,e)
  | .defined _ _ body, e => body.value v e

variable {M : Model} {w : M.World} {v : Valuation} (R : Realization M w v)

def Matches {Γ : List Ty} (e : Env v Γ) (ρ : Nat → M.Value) : Prop :=
  ∀ {t} (i : Index Γ t), ρ i.pos = R.encode t (i.get v e)

/-- Fundamental lemma for the typed language, including open terms under binders. -/
theorem correct {Γ : List Ty} {a : Ty} : ∀ (c : Code Γ a) (e : Env v Γ) (ρ : Nat → M.Value), Matches R e ρ →
    M.eval w ρ c.source = R.encode a (c.value v e)
  | .atom p, _, _, _ => R.atom p
  | .free x, _, _, _ => R.free x
  | .bound i, _, _, h => h i
  | .app f x, e, ρ, h =>
    (congr (congrArg M.apply (correct f e ρ h)) (correct x e ρ h)).trans (R.app _ _ _ _)
  | .lam t body, e, _, h =>
    R.lam t _ _ _ fun x => correct body (x,e) _ fun
      | .here => rfl
      | .there i => h i
  | .defined _ _ body, e, ρ, h => correct body e ρ h

include R in
theorem reflects (c : Code [] .bool) : M.TrueAt w c.source ↔ c.value v () :=
  (congrArg M.holds (correct R c () (fun _ => M.dummy) (fun i => nomatch i))).to_iff.trans
    (R.holds _)

include R in
theorem sequent (hs : List (Code [] .bool)) (g : Code [] .bool) :
    (M.AllAt w (hs.map Code.source) → M.TrueAt w g.source) ↔
    ((∀ h ∈ hs, h.value v ()) → g.value v ()) :=
  ⟨fun f H => (reflects R g).mp (f fun _ ht =>
    (List.mem_map.mp ht).elim fun h e => e.2 ▸ (reflects R h).mpr (H h e.1)),
   fun f H => (reflects R g).mpr (f fun h hh =>
    (reflects R h).mp (H _ (List.mem_map_of_mem hh)))⟩

theorem Valuation.nonempty (v : Valuation) : ∀ t : Ty, Nonempty (v.den t)
  | .param n => v.inhabited n
  | .bool => ⟨True⟩
  | .nat => ⟨Nat.zero⟩
  | .named n => v.ops.inhabited n
  | .binary n a b => v.ops.combine n _ _ (v.nonempty a) (v.nonempty b)
  | .ternary n a b c =>
    v.ops.combine3 n _ _ _ (v.nonempty a) (v.nonempty b) (v.nonempty c)
  | .list _ => ⟨[]⟩
  | .fn _ b => (v.nonempty b).elim fun y => ⟨fun _ => y⟩

noncomputable def withSelection (v : Valuation) : Valuation :=
  {v with select := fun t => @Classical.epsilon _ (v.nonempty t)}

def unchanged (v : Valuation) := v

/-- The kernel checks the source term and the specialized declaration type
    independently against the two projections of the same typed code. -/
def Accurate (source : Term) (predicate : Valuation → Prop) (interpret : Valuation → Valuation) :=
  ∀ (M : Model) (w : M.World) (v : Valuation), Realization M w (interpret v) →
    (M.TrueAt w source ↔ predicate v)

theorem certificate (interpret : Valuation → Valuation) (c : Code [] .bool) :
    Accurate c.source (fun v => c.value (interpret v) ()) interpret :=
  fun _ _ _ r => reflects r c

end Hol2Lean.Bridge
