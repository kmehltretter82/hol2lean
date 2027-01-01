import Hol2Lean.CakeML.Trace
import Hol2Lean.CakeML.CanonicalProof

namespace Hol2Lean.CakeML.Tests
open Candle Candle.Faithful Store Source.Facts

/- Use the public article theorems with entirely arbitrary static typing.
   No weakening laws about expressions or functions enter these signatures. -/
variable (S : Static)

example : Meaning.Holds (Source.Table.table S) store_assign_type_sound.source :=
  store_assign_type_sound.holds S

example : Meaning.Holds (Source.Table.table S) store_alloc_type_sound.source :=
  store_alloc_type_sound.holds S

example : Meaning.Holds (Source.Table.table S) type_v_cases.source := type_v_cases.holds S

example (W : WithWeakening) : Meaning.Holds (Weakening.Table.table W)
    Weakening.type_v_weakening.source := Weakening.type_v_weakening.holds W

private theorem emptyOK : ctOK fempty := by
  simp [ctOK, fevery, flookup_empty]

private theorem emptyTyped : typeStore (typeV S) fempty [] fempty := by
  simp [typeStore, flookup_empty, CakeML.lookup]

private theorem freeInt : checkFree 0 [] Tint := by simp [Tint,checkFree]

private def num (i : Int) : Value S.Expr := .lit (.int i)

/-- Allocate two cells, with the second pointing at the first. Overwrite
    the first and retain both entries in the final store typing. -/
theorem roundTrip :
    ∃ types, typeStore (typeV S) fempty [.ref (num S 2), .ref (.loc True 0)] types ∧
      flookup types 0 = some (.ref Tint) ∧ flookup types 1 = some (.ref (Tref Tint)) := by
  obtain ⟨s,e,i,_,ha,hs,hi⟩ := store_alloc_type_sound S fempty fempty [] (.ref (num S 1)) (.ref Tint)
    ⟨emptyOK,emptyTyped S,roll .int⟩
  cases Prod.mk.inj ha with
  | intro ea ei =>
    subst s i
    obtain ⟨s',e',j,ext,hb,hs',hj⟩ := store_alloc_type_sound S fempty e _ (.ref (.loc True 0))
      (.ref (Tref Tint)) ⟨emptyOK,hs,roll (.ref ⟨freeInt,hi⟩)⟩
    have old := store_type_extension_weakS Nat CellType _ _ ext 0 (.ref Tint) hi
    cases Prod.mk.inj hb with
    | intro eb ej =>
      subst s' j
      obtain ⟨s'',assigned,typed⟩ := store_assign_type_sound S fempty e' _ (.ref (num S 2))
        (.ref Tint) 0 ⟨hs',old,roll .int⟩
      simp [assign, CakeML.lookup, sameKind] at assigned
      subst s''
      exact ⟨e',typed,old,hj⟩

example : ∃ types, typeV S 0 fempty types (.loc True 0) (Tref Tint) ∧
    typeV S 0 fempty types (num S 2) Tint := by
  obtain ⟨e,hs,h0,h1⟩ := roundTrip S
  obtain ⟨v,hv,tv⟩ := type_s_reference S _ _ _ _ _ ⟨hs,h1⟩
  obtain ⟨w,hw,tw⟩ := type_s_reference S _ _ _ _ _ ⟨hs,h0⟩
  simp [CakeML.lookup] at hv hw
  subst v w
  exact ⟨e,tv,tw⟩

-- Starting from the previous result, allocate a byte array and update the
-- first cell. The old reference remains valid in the extended type map.
example : ∃ (s : Memory (Value S.Expr)) (e : StoreTypes), s.length = 3 ∧ typeStore (typeV S) fempty s e ∧
    typeV S 0 fempty e (.loc True 0) (Tref Tint) := by
  obtain ⟨e,hs,h0,_⟩ := roundTrip S
  have writes : Trace.Typed S fempty 2 e [.push (.bytes []), .put 0 (.ref (num S 7))]
      3 (fupdate e (2,.bytes)) :=
    .push (t := .bytes) True.intro (.put (t := .ref Tint) (by simp [flookup_update,h0]) (roll .int) .nil)
  obtain ⟨_,s,_,len,typed⟩ := Trace.sound writes emptyOK hs rfl
  exact ⟨s,_,len,typed,Trace.preserve writes emptyOK hs rfl (roll (.ref ⟨freeInt,h0⟩))⟩

example : ¬ typeV S 1 fempty fempty (.vector []) (Tvector (.db 0)) := by
  intro h
  cases unroll h with
  | vector ht => simpa [checkFree] using ht.1

example (v : Value S.Expr) (mode : ThunkMode) (t : CellType) :
    ¬typeCell (typeV S) fempty fempty (.thunk mode v) t := by
  cases t <;> simp [typeCell]

example : assign 1 (.ref 3) [.ref 1] = none := by simp [assign,CakeML.lookup]
example : assign 0 (.array [2]) [.ref 1] = none := by simp [assign,CakeML.lookup,sameKind]
example : assign 0 (.thunk .evaluated 2) [.thunk .pending 1] = some [.thunk .evaluated 2] := by
  simp [assign,CakeML.lookup,sameKind]
example : assign 0 (.thunk .pending 2) [.thunk .evaluated 1] = none := by
  simp [assign,CakeML.lookup,sameKind]

-- A concrete interpretation of the two parameters. Each body here is
-- an integer constant, and each named function takes an integer argument.
private def constants : WithWeakening where
  Expr := Int
  inhabited := inferInstance
  typeE := fun _ _ _ t => t = Tint
  typeFuns := fun _ _ fs bs => bs = fs.map (fun p => (p.1,Tfn Tint Tint))
  expansion := ⟨fun _ _ _ _ _ _ _ _ _ _ => id, fun _ _ _ _ _ _ _ _ => id⟩

private def Γ : TypeEnv := ⟨nsEmpty,nsEmpty,nsEmpty⟩
private def env : SemEnv (Value constants.Expr) := ⟨nsEmpty,nsEmpty⟩

private theorem absent (i : Ident MLString MLString) : nsLookup (nsEmpty : Names A) i = none := by
  cases i <;> simp [nsEmpty,nsLookup,Lib.lookup,Lib.optionCase]

private theorem valid : okEnv Γ := by
  simp [okEnv,Γ,okVals,okCtors,okAbbrev,nsAll,absent]

private theorem emptyMatch {A B : Type} (r : Ident MLString MLString → A → B → Prop) : nsAll2 r nsEmpty nsEmpty := by
  have empty (A : Type) (path : List MLString) :
      nsLookupMod (nsEmpty : Names A) path = none ↔ path ≠ [] := by
    cases path <;> simp [nsEmpty,nsLookupMod,Lib.lookup,Lib.optionCase]
  simp [nsAll2,nsSub,absent,empty]

example (x : MLString) (body : Int) :
    typeV constants.toStatic 3 fempty fempty (.closure env x body) (Tfn Tint Tint) := by
  apply Weakening.type_v_weakening constants 0 fempty fempty _ _ _ 3 _ _
    ⟨.inl rfl,fun _ _ => id,fun _ _ => id⟩
  exact roll (.closure (Γ := Γ) (Δ := .empty)
    ⟨valid,True.intro,rfl,emptyMatch _,emptyMatch _,freeInt,rfl⟩)

private def integerBodies : Expressions := ⟨Int,inferInstance,fun _ _ _ t => t = Tint⟩

private theorem oneFunction (f x : MLString) (body : Int) :
    Functions integerBodies Γ (.name f 0 (Tfn Tint Tint) .empty) [(f,x,body)] [(f,Tfn Tint Tint)] :=
  .cons (by simp [Tfn, Tint, checkFree]) rfl .nil rfl

example (f x : MLString) (body : Int) :
    typeV integerBodies.toStatic 0 fempty fempty (.recclosure env [(f,x,body)] f) (Tfn Tint Tint) := by
  refine roll (.recclosure (Γ := Γ) (Δ := .empty) (bs := [(f,Tfn Tint Tint)])
    ⟨valid,True.intro,rfl,emptyMatch _,emptyMatch _,oneFunction f x body,?_,?_,?_⟩)
  all_goals simp [Lib.lookup]

example (f x : MLString) (body : Int) :
    ¬ Functions integerBodies Γ .empty [(f,x,body),(f,x,body)] [(f,Tfn Tint Tint),(f,Tfn Tint Tint)] := by
  intro h
  cases h with
  | cons _ _ _ fresh => simp [Lib.lookup] at fresh

example (X : Expressions) (v : Value X.Expr) (h : typeV X.toStatic 0 fempty fempty v Tint) :
    ∃ i, v = .lit (.int i) :=
  (Forms.prim_canonical_values_thm X 0 fempty fempty v [] Tint Tint [] Tint).1 ⟨h,emptyOK⟩

example (X : Expressions) :
    Meaning.Holds (Forms.Table.table X) Forms.prim_canonical_values_thm.source :=
  Forms.prim_canonical_values_thm.holds X

-- A duplicate binding is shadowed during lookup, but induction must
-- still cover both values, even in a submodule.
example (m n : MLString) (a b : Nat) :
    let ns := nsLift m (NS.bind [(n,a),(n,b)] [])
    nsLookup ns (.long m (.short n)) = some a ∧ nsValues ns b := by
  dsimp only
  constructor
  · simp [nsLift,nsLookup,Lib.lookup,Lib.optionCase]
  · simp [nsLift,nsValues]

-- Guard against proving the trace directly while bypassing the source contracts.
open Lean in
run_cmd do
  let mut used := #[]
  for n in [``Trace.sound, ``Trace.preserve] do
    used := used ++ ((← getConstInfo n).value! (allowOpaque := true)).getUsedConstants
  for law in [``store_assign_type_sound, ``store_alloc_type_sound, ``store_type_extension_refl,
      ``store_type_extension_trans, ``store_type_extension_weakS] do
    unless used.contains law do throwError "trace proof no longer uses {law}"
  for n in [``Trace.sound, ``Trace.preserve, ``roundTrip] do
    discard <| Statements.checkedAxioms n

end Hol2Lean.CakeML.Tests

-- A separately translated statement has no evidence, even if a proof
-- under the same model has already been imported in another namespace.
namespace Hol2Lean.CakeML.Tests.Translation
open Candle Candle.Faithful Store

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Weakening.checkedTable
  Statements.stateAll Weakening.valueWeakening T
  let (facts,_) ← Alignment.inspect T
    ⟨"valueWeakening", Weakening.valueWeakening, ← getCurrNamespace, []⟩
  unless facts.map (·.proved) == [false] do throwError "translation counted as a proof"

example : type_v_weakening := Weakening.type_v_weakening

-- Sharing type_v across the two models requires the explicit projection.
open Lean in
run_cmd do
  let T ← ofExcept Weakening.checkedTable
  let U ← ofExcept Source.checkedTable
  let slot (table : Statements.Table) := table.constants.findIdx? fun t =>
    Statements.nameOf t == "HOL4.typeSoundInvariants.type_v"
  let some i := slot T | throwError "missing type_v from weakening"
  let some j := slot U | throwError "missing type_v from store typing"
  let err ← try
    Alignment.agree T i U j
    pure ""
  catch e => e.toMessageData.toString
  unless err.contains "expected a projection" do throwError "missing projection check: {err}"

end Hol2Lean.CakeML.Tests.Translation
