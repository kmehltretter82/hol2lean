import Hol2Lean.CakeML.ReferenceEnv
import Hol2Lean.CakeML.Constructors

namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env} {n : Nat}

/-- Only True and False have the Boolean type. ctMap_ok ties the type to
    one stamp family, and ctMap_has_bools lists its two constructors. -/
theorem boolCanonical {v : Value staticModel.Expr} (ok : ctOK c) (bools : hasBooleans c) (hv : Has n c m v Tbool) :
    ∃ b, asBool v = some b := by
  generalize eq : Tbool = t at hv
  replace eq := eq.symm
  cases unroll hv
  case con vs names args fields tag i h =>
    obtain ⟨_,_,rel,entry⟩ := h
    obtain ⟨rfl,rfl⟩ := Ty.app.inj eq
    have same := ok.2.2.2 _ _ _ _ _ _ _ ⟨entry,bools.1⟩
    cases tag <;> simp only [sameType] at same
    subst same
    rename_i x p
    have empty : fields = [] → vs = [] := by
      rintro rfl
      cases vs <;> simp_all [specialize,listRel]
    by_cases y : (x,p) = (lit "True",1)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
      have := Prod.mk.inj (Option.some.inj (entry.symm.trans bools.1))
      rw [empty (Prod.mk.inj this.2).1]
      exact ⟨true,asBoolYes⟩
    by_cases z : (x,p) = (lit "False",0)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      have := Prod.mk.inj (Option.some.inj (entry.symm.trans bools.2.1))
      rw [empty (Prod.mk.inj this.2).1]
      exact ⟨false,asBoolNo⟩
    exact absurd (entry.symm.trans (bools.2.2 x p ⟨y,z⟩)) nofun
  case recclosure h =>
    obtain ⟨a,b,e,_⟩ := Functions.shape (X := expressions) h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    exact absurd (e.symm.trans eq) (by simp [Tfn,Tbool])
  all_goals
    exact absurd eq (by
      simp [Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,Ttup,Tfn,Tref,Tword8array,Tarray,Tvector,Tbool]
      try first | decide | exact fun _ => by decide)

theorem relLength {r : A → B → Prop} : ∀ {xs ys}, listRel r xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _::_, _::_, h => congrArg Nat.succ (relLength h.2)
  | [], _::_, h | _::_, [], h => False.elim h

/-- The run-time check and the construction succeed for the typed arguments. -/
def Builds (n : Nat) (c : Ctors) (g : TypeEnv) (q : Option Name) (ts : List Ty) (t : Ty) : Prop :=
  ∀ ⦃env d m⦄, Matches c m env g d → conCheck env.c q ts.length ∧
    ∀ ⦃f vs⦄, listRel (Has n c f) vs ts → ∃ v, buildConv env.c q vs = some v ∧ Has n c f v t

theorem buildsTuple (ts) : Builds n c g none ts (Ttup ts) :=
  fun _ _ _ _ => ⟨trivial,fun _ _ h => ⟨_,rfl,roll (.tuple h)⟩⟩

theorem buildsNamed {names fields args i k} (free : ∀ a ∈ args, checkFree n [] a)
    (len : List.length names = List.length args) (entry : nsLookup g.c k = some (names,fields,i)) :
    Builds n c g (some k) (specialize names args fields) (.app args i) := by
  intro env d m he
  obtain ⟨⟨size,stamp⟩,found,sig,arity⟩ := he.1.2.1 _ _ entry
  simp only [conCheck,buildConv,resolveEq]
  erw [found]
  exact ⟨by simpa [specialize] using arity,fun _ _ h => ⟨_,rfl,roll (.con ⟨free,len,h,sig⟩)⟩⟩

end Hol2Lean.CakeML.Ref
