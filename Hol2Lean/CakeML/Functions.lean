import Hol2Lean.CakeML.ValueTyping

/- Interpret the final two rules of the mutually defined type_e,
   type_es and type_funs. Only the body judgment remains a parameter. -/
namespace Hol2Lean.CakeML
open Candle (MLString)

structure Expressions where
  Expr : Type
  inhabited : Nonempty Expr
  typeE : TypeEnv → Context → Expr → Ty → Prop

instance (X : Expressions) : Nonempty X.Expr := X.inhabited

inductive Functions (X : Expressions) (Γ : TypeEnv) (Δ : Context) :
    Funs X.Expr → Bindings → Prop where
  | nil : Functions X Γ Δ [] []
  | cons : checkFree (numTvs Δ) [] (Tfn a b) →
      X.typeE Γ (.name x 0 a Δ) e b → Functions X Γ Δ fs bs → Lib.lookup bs f = none →
      Functions X Γ Δ ((f,x,e) :: fs) ((f,Tfn a b) :: bs)

def Expressions.toStatic (X : Expressions) : Static :=
  ⟨X.Expr,X.inhabited,X.typeE,Functions X⟩

noncomputable def findRec (f : MLString) (fs : List (MLString × A × B)) := Lib.lookup fs f

namespace Functions
variable {X : Expressions} {Γ : TypeEnv} {Δ : Context} {fs : Funs X.Expr}
  {bs : Bindings} {f x : MLString} {body : X.Expr} {t : Ty}

theorem shape (h : Functions X Γ Δ fs bs) (atKey : Lib.lookup bs f = some t) :
    ∃ a b, t = Tfn a b ∧ checkFree (numTvs Δ) [] (Tfn a b) := by
  induction h with
  | nil => contradiction
  | cons free _ _ _ ih =>
    rw [Lib.lookup] at atKey
    split at atKey
    · exact ⟨_,_,(Option.some.inj atKey).symm,free⟩
    · exact ih atKey

theorem lookup (h : Functions X Γ Δ fs bs) (mem : (f,x,body) ∈ fs) :
    ∃ t, Lib.lookup bs f = some t := by
  induction h with
  | nil => contradiction
  | cons _ _ _ _ ih =>
    rw [Lib.lookup]
    split
    · exact ⟨_,rfl⟩
    · apply ih
      rcases List.mem_cons.mp mem with e | m
      · cases e
        contradiction
      · exact m

theorem find (h : Functions X Γ Δ fs bs) (atKey : Lib.lookup bs f = some t) :
    ∃ x e, findRec f fs = some (x,e) := by
  unfold findRec
  induction h with
  | nil => contradiction
  | cons _ _ _ _ ih =>
    rw [Lib.lookup] at atKey ⊢
    split
    · exact ⟨_,_,rfl⟩
    · split at atKey <;> first | contradiction | exact ih atKey

theorem bodyTyped {a b} (h : Functions X Γ Δ fs bs) (found : findRec f fs = some (x,body))
    (atKey : Lib.lookup bs f = some (Tfn a b)) :
    X.typeE Γ (.name x 0 a Δ) body b ∧ checkFree (numTvs Δ) [] (Tfn a b) := by
  unfold findRec at found
  induction h with
  | nil => contradiction
  | cons free typed _ _ ih =>
    rw [Lib.lookup] at atKey found
    split at found
    · split at atKey <;> try contradiction
      cases Option.some.inj found
      cases Option.some.inj atKey
      exact ⟨typed,free⟩
    · split at atKey <;> first | contradiction | exact ih found atKey

end Functions
end Hol2Lean.CakeML
