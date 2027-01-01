import Hol2Lean.Bridge
import Hol2Lean.Package

namespace Hol2Lean.Bridge
open Lean

deriving instance Lean.ToExpr for Hol2Lean.Ty
deriving instance Lean.ToExpr for Hol2Lean.Var
deriving instance Lean.ToExpr for Hol2Lean.Term

private def atom (n : String) (a : Ty) : Check Expr :=
  match n, a with
  | "=", .fn t _ => return mkApp (mkConst ``Primitive.eq) (toExpr t)
  | "select", .fn _ t => return mkApp (mkConst ``Primitive.select) (toExpr t)
  | "HOL4.bool.T", _ => return mkConst ``Primitive.top
  | "Number.Natural.zero", _ => return mkConst ``Primitive.zero
  | "Number.Natural.suc", _ => return mkConst ``Primitive.succ
  | "HOL4.bool.!", .fn (.fn t _) _ => return mkApp (mkConst ``Primitive.all) (toExpr t)
  | "HOL4.bool./\\\\", _ => return mkConst ``Primitive.conj
  | "HOL4.min.==>", _ => return mkConst ``Primitive.imp
  | "HOL4.list.NIL", .list t => return mkApp (mkConst ``Primitive.nil) (toExpr t)
  | "HOL4.list.CONS", .fn t _ => return mkApp (mkConst ``Primitive.cons) (toExpr t)
  | "HOL4.list.APPEND", .fn (.list t) _ => return mkApp (mkConst ``Primitive.append) (toExpr t)
  | "HOL4.list.REVERSE", .fn (.list t) _ => return mkApp (mkConst ``Primitive.reverse) (toExpr t)
  | _, _ => throw s!"unsupported primitive {n}"

private def index (t : Ty) : List Ty → Nat → Check Expr
  | [], _ => throw "unbound index"
  | _ :: Γ, 0 => return mkApp2 (mkConst ``Index.here) (toExpr t) (toExpr Γ)
  | a :: Γ, k+1 =>
    return mkApp4 (mkConst ``Index.there) (toExpr Γ) (toExpr t) (toExpr a) (← index t Γ k)

-- This compiler and the pretty printer may both be wrong. The kernel checks
-- the erasure against the original tree and the value against the actual type.
private def reify (Γ : List Ty) : Hol2Lean.Term → Check Expr
  | .declared n .. => throw s!"no closed primitive certificate for {n}"
  | .const n a =>
    return mkApp3 (mkConst ``Code.atom) (toExpr a) (toExpr Γ) (← atom n a)
  | .bound k a =>
    return mkApp3 (mkConst ``Code.bound) (toExpr Γ) (toExpr a) (← index a Γ k)
  | .free x => return mkApp2 (mkConst ``Code.free) (toExpr Γ) (toExpr x)
  | .app f x => do
    let .fn a b := f.ty | throw "expected a function"
    return mkApp5 (mkConst ``Code.app) (toExpr Γ) (toExpr a) (toExpr b) (← reify Γ f) (← reify Γ x)
  | .lam a t =>
    return mkApp4 (mkConst ``Code.lam) (toExpr Γ) (toExpr t.ty) (toExpr a) (← reify (a :: Γ) t)
  | .defined i args body =>
    return mkApp5 (mkConst ``Code.defined) (toExpr Γ) (toExpr body.ty) (toExpr i)
      (toExpr args) (← reify Γ body)

/-- Instantiate the *kernel type*, without going through the renderer.
    The public universes remain independent. This certificate checks their
    common small-type specialization at an arbitrary valuation. -/
private def predicate (info : ConstantInfo) (s : Seq) : Check Expr := do
  let v := mkBVar 0
  let mut result := info.type.instantiateLevelParams info.levelParams
    (info.levelParams.map fun _ => Level.zero)
  for n in s.params do
    let .forallE _ _ body _ := result | throw "expected a type parameter"
    let ty := mkApp2 (mkConst ``Valuation.types) v (toExpr n)
    let .forallE _ _ body _ := body.instantiate1 ty | throw "expected a Nonempty argument"
    result := body.instantiate1 (mkApp2 (mkConst ``Valuation.inhabited) v (toExpr n))
  return mkLambda `v .default (mkConst ``Valuation) result

def certify (target : Name) (s : Seq) : CoreM Unit := do
  unless s.hyps.isEmpty && s.vars.isEmpty do
    throwError "expected a closed export for {target}"
  let code ← ofExcept (reify [] s.goal)
  let pred ← ofExcept (predicate (← getConstInfo target) s)
  let selector := mkConst (if s.usesSelect then ``withSelection else ``unchanged)
  addDecl (.thmDecl {
    name := target ++ `correspondence
    levelParams := []
    type := mkApp3 (mkConst ``Accurate) (toExpr s.goal) pred selector
    value := mkApp2 (mkConst ``certificate) selector code
  })

end Hol2Lean.Bridge
