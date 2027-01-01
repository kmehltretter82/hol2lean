import Hol2Lean.CakeML.Opening
import Hol2Lean.CakeML.Patterns

/- Shape assertions and opened type environments. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Classical

inductive WordSize where
  | w8 | w64
  deriving Inhabited, DecidableEq

/-- The types of primitive operands. -/
inductive Prim where
  | bool | int | char | str | word (n : WordSize) | float64
  deriving Inhabited, DecidableEq

def primType : Prim → Ty
  | .bool => Tbool | .int => Tint | .char => Tchar | .str => Tstring
  | .word .w8 => Tword8 | .word .w64 => Tword64 | .float64 => Tdouble

inductive Shape where
  | any
  | prim (p : Prim)
  | con (k : Name)
  | tuple (ss : List Shape)
  | list (s : Shape)
  deriving Inhabited

mutual
  /-- Shapes that every value of the type has. -/
  def typeShape (n : Nat) (g : TypeEnv) : Shape → Ty → Prop
    | .any, _ => True
    | .prim p, t => t = primType p
    | .con k, t => ∃ m bs, TypedPat n g (.con (some k) (List.replicate m .any)) t bs
    | .tuple ss, t => ∃ ts, t = Ttup ts ∧ typeShapes n g ss ts
    | .list s, t => ∃ u, t = Tlist u ∧ typeShape n g s u
  def typeShapes (n : Nat) (g : TypeEnv) : List Shape → List Ty → Prop
    | [], [] => True
    | s::ss, t::ts => typeShape n g s t ∧ typeShapes n g ss ts
    | _, _ => False
end

variable {n m : Nat} {g o : TypeEnv} {path : List MLString}

mutual
  theorem shapeMono (le : n ≤ m) : ∀ s t, typeShape n g s t → typeShape m g s t
    | .any, _, _ => by rw [typeShape]; trivial
    | .prim _, _, h => by rw [typeShape] at h ⊢; exact h
    | .con _, _, h => by
      rw [typeShape] at h ⊢
      exact h.imp fun _ => Exists.imp fun _ p => p.mono le
    | .tuple ss, _, h => by
      rw [typeShape] at h ⊢
      exact h.imp fun ts h => ⟨h.1,shapesMono le ss ts h.2⟩
    | .list s, _, h => by
      rw [typeShape] at h ⊢
      exact h.imp fun t h => ⟨h.1,shapeMono le s t h.2⟩
  theorem shapesMono (le : n ≤ m) : ∀ ss ts, typeShapes n g ss ts → typeShapes m g ss ts
    | [], [], _ => by rw [typeShapes]; trivial
    | s::ss, t::ts, h => by
      rw [typeShapes] at h ⊢
      exact ⟨shapeMono le s t h.1,shapesMono le ss ts h.2⟩
    | [], _::_, h | _::_, [], h => by simp [typeShapes] at h
end

def extendTypes (o g : TypeEnv) : TypeEnv := ⟨nsAppend o.v g.v,nsAppend o.c g.c,nsAppend o.t g.t⟩

noncomputable def openTypes (path : List MLString) (g : TypeEnv) : Option TypeEnv :=
  Lib.optionCase (nsOpen path g.v) none fun v => Lib.optionCase (nsOpen path g.c) none fun c =>
    Lib.optionCase (nsOpen path g.t) none fun t => some ⟨v,c,t⟩

theorem openParts (h : openTypes path g = some o) :
    nsOpen path g.v = some o.v ∧ nsOpen path g.c = some o.c ∧ nsOpen path g.t = some o.t := by
  unfold openTypes at h
  cases v : nsOpen path g.v <;> simp only [v,Lib.optionCase] at h <;> try cases h
  cases c : nsOpen path g.c <;> simp only [c] at h <;> try cases h
  cases t : nsOpen path g.t <;> simp only [t] at h <;> cases h
  exact ⟨rfl,rfl,rfl⟩

theorem okOpen (ok : okEnv g) (h : openTypes path g = some o) : okEnv o :=
  have ⟨v,c,t⟩ := openParts h
  ⟨fun _ _ e => ok.1 _ _ (openLookup v e),fun _ _ e => ok.2.1 _ _ (openLookup c e),
    fun _ _ e => ok.2.2 _ _ (openLookup t e)⟩

theorem okExtend (ok : okEnv g) (inner : okEnv o) : okEnv (extendTypes o g) :=
  ⟨fun _ _ e => (appendSome e).elim (inner.1 _ _) (ok.1 _ _),
    fun _ _ e => (appendSome e).elim (inner.2.1 _ _) (ok.2.1 _ _),
    fun _ _ e => (appendSome e).elim (inner.2.2 _ _) (ok.2.2 _ _)⟩

end Hol2Lean.CakeML.Ref
