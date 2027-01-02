import Hol2Lean.CakeML.Programs

/- CakeML's initial state satisfies the invariant, so the soundness theorem
   covers every well-typed program. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString FMap lit alistToFmap firstBinding)
open Candle.Faithful Store Source.Facts

/-- What the initial declarations leave behind. -/
def startState (ffi : Foreign α) : State α :=
  {State.start ffi with
    nextType := 2, nextExn := 4, ptrEq := fun _ _ => false, evalOracle := fun _ => (some (lit ""),fun _ _ _ => 0)}

def startEnv : Env where
  v := nsEmpty
  c := fromList [(lit "::",2,.typeStamp (lit "::") 1 1), (lit "[]",0,.typeStamp (lit "[]") 1 0),
    (lit "True",0,.typeStamp (lit "True") 0 1), (lit "False",0,.typeStamp (lit "False") 0 0),
    (lit "Subscript",0,.exnStamp 3), (lit "Div",0,.exnStamp 2), (lit "Chr",0,.exnStamp 1), (lit "Bind",0,.exnStamp 0)]

theorem initialRun (ffi : Foreign α) : initialState ffi = some (startState ffi,startEnv) := by
  rfl

private def used : Stamp → Prop
  | .typeStamp _ id _ => id < 2
  | .exnStamp id => id < 4

private theorem entryValid : ∀ p ∈ initialEntries, p.2.2.2 ∈ [Tlist_num,Tbool_num,Texn_num] ∧ used p.1 := by
  simp [initialEntries,used]

private theorem typesOK : okEnv initialTypes :=
  ⟨allEmpty,allList (P := fun p : List MLString × List Ty × Nat => ∀ t ∈ p.2.1, checkFree 0 p.1 t) (by
      simp [Tlist,checkFree]),
    allList (P := fun p : List MLString × Ty => checkFree 0 p.1 p.2) (by simp [checkFree])⟩

/-- The initial state satisfies the invariant. The numbers in `ids` may be
    used for new datatypes. -/
theorem initialInvariant (ffi : Foreign α) {ids : Nat → Prop}
    (free : disjoint ids (Lib.listSet [Tlist_num,Tbool_num,Texn_num])) :
    Invariant (startState ffi) startEnv initialCtors Candle.Faithful.fempty ids initialTypes where
  types := typesOK
  ctors := initialGood
  stamps := by
    refine ⟨fun i mem used => ?_,fun k id pos => ⟨fun h => ?_,fun h => ?_⟩⟩
    · obtain ⟨k,p,h,rfl⟩ := idsIff.mp used
      exact free _ mem (entryValid _ (initialMem h)).1
    · obtain ⟨p,h⟩ := domIff.mp h
      exact (entryValid _ (initialMem h)).2
    · obtain ⟨p,h⟩ := domIff.mp h
      exact (entryValid _ (initialMem h)).2
  values := by
    refine ⟨relList (q := typeCtor initialCtors ()) ?_,relEmpty⟩
    obtain ⟨_,⟨yes,no,_⟩,⟨bind,chr,div,sub⟩,nil,cons,_⟩ := initialGood
    exact ⟨⟨rfl,cons,rfl⟩,⟨rfl,nil,rfl⟩,⟨rfl,yes,rfl⟩,⟨rfl,no,rfl⟩,⟨rfl,sub,rfl⟩,⟨rfl,div,rfl⟩,⟨rfl,chr,rfl⟩,
      ⟨rfl,bind,rfl⟩,trivial⟩
  store := fun k => by
    simp only [flookup_empty,reduceCtorEq,exists_false,false_and]
    exact ⟨⟨nofun,fun ⟨_,h⟩ => by cases h⟩,nofun⟩

theorem initialNumbers : ∀ i, idsOf initialCtors i → initialIds i := by
  intro i mem
  obtain ⟨k,p,h,rfl⟩ := idsIff.mp mem
  have := (entryValid _ (initialMem h)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  rcases this with e | e | e <;> rw [e] <;> simp [initialIds,Lib.listSet,primitiveTypes]

/-- No program accepted by CakeML's type system runs into a type error when
    it starts in CakeML's initial state. -/
theorem programsSafe {ffi : Foreign α} {s env x ds ids o b} (start : initialState ffi = some (s,env))
    (typed : TypedDecs x initialTypes ds ids o) (free : disjoint ids (Lib.listSet [Tlist_num,Tbool_num,Texn_num]))
    (run : programBehaves s env ds b) : b ≠ .fail := by
  cases (initialRun ffi).symm.trans start
  exact typed.safe (initialInvariant ffi free) run

end Hol2Lean.CakeML.Ref
