import Init

/- A shallow HOL interpretation independent of article syntax. A valuation
   supplies a nonempty Lean type per type variable, a value per free variable,
   and proofs of all hypotheses. Bound variables are Lean binders. HOL bool
   denotes Prop, including in arguments, results and equality. -/
namespace Hol2Lean

universe u v

namespace Replay

-- HOL function spaces are nondependent. A constant function witnesses
-- nonemptiness without invoking choice for a family of codomains.
scoped instance (priority := high) nonemptyFun {α : Type u} {β : Type v} [h : Nonempty β] :
    Nonempty (α → β) :=
  h.elim fun y => ⟨fun _ => y⟩

end Replay

/-- One step at a valuation. Its index is the proposition it establishes.
    The two directions of deduction get precisely their extra local assumption.
    In abstraction the context is fixed outside the quantifier. -/
inductive Inference : Prop → Prop where
  | external {p : Prop} (proof : p) : Inference p
  | assume {p : Prop} (h : p) : Inference p
  | refl {α : Type u} (x : α) : Inference (x = x)
  | betaConv {α : Type u} {β : Type v} (f : α → β) (x : α) :
      Inference ((fun y => f y) x = f x)
  | sym {α : Type u} {x y : α} (e : x = y) : Inference (y = x)
  | trans {α : Type u} {x y z : α} (e : x = y) (d : y = z) : Inference (x = z)
  | appThm {α : Type u} {β : Type v} {f g : α → β} {x y : α}
      (e : f = g) (d : x = y) : Inference (f x = g y)
  | absThm {α : Type u} {β : Type v} {f g : α → β}
      (e : ∀ x, f x = g x) : Inference (f = g)
  | eqMp {p q : Prop} (e : p = q) (h : p) : Inference q
  | deductAntisym {p q : Prop} (a : q → p) (b : p → q) : Inference (p = q)
  | subst {Ω : Sort u} {P : Ω → Prop} (h : ∀ x, P x) (x : Ω) : Inference (P x)

/-- Substitution is dependent function application. Each type, term and
    hypothesis argument instantiates one binder of a universally closed sequent. -/
theorem sound {p : Prop} (d : Inference.{u,v} p) : p :=
  Inference.rec (motive := fun q _ => q)
    (fun h => h) (fun h => h)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun e => e.symm) (fun e d => e.trans d)
    (fun e d => congr e d) (fun e => funext e)
    (fun e h => Eq.mp e h) (fun a b => propext ⟨b,a⟩)
    (fun h x => h x) d

-- Rules that use fewer universes specialize the unused levels to zero.
theorem soundEq {p : Prop} (d : Inference.{u,0} p) : p := sound d
theorem soundProp {p : Prop} (d : Inference.{0,0} p) : p := sound d
end Hol2Lean
