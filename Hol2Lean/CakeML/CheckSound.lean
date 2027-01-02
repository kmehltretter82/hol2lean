import Hol2Lean.CakeML.ReferenceEnv
import Hol2Lean.CakeML.Booleans

/- Before a declaration runs, CakeML checks that every constructor in it has
   the right number of arguments. Well-typed expressions pass. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

variable {r : Names (Nat × Stamp)}

@[simp] theorem checkRaise (a) : checkCtors r (.raise a) ↔ checkCtors r a := by simp only [checkCtors,ctorsHold]
@[simp] theorem checkFn (x a) : checkCtors r (.fn x a) ↔ checkCtors r a := by simp only [checkCtors,ctorsHold]
@[simp] theorem checkTyped (a t) : checkCtors r (.typed a t) ↔ checkCtors r a := by simp only [checkCtors,ctorsHold]
@[simp] theorem checkLocated (a l) : checkCtors r (.located a l) ↔ checkCtors r a := by
  simp only [checkCtors,ctorsHold]
@[simp] theorem checkAssert (a s) : checkCtors r (.assert a s) ↔ checkCtors r a := by
  simp only [checkCtors,ctorsHold]
@[simp] theorem checkLit (l) : checkCtors r (.lit l) := by simp only [checkCtors,ctorsHold]
@[simp] theorem checkVar (x) : checkCtors r (.var x) := by simp only [checkCtors,ctorsHold]

@[simp] theorem checkCon (k es) :
    checkCtors r (.con k es) ↔ conCheck r k es.length ∧ ∀ e ∈ es, checkCtors r e := by
  simp only [checkCtors,ctorsHold,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
@[simp] theorem checkApp (op es) : checkCtors r (.app op es) ↔ ∀ e ∈ es, checkCtors r e := by
  simp only [checkCtors,ctorsHold,List.all_eq_true]
@[simp] theorem checkLog (op a b) : checkCtors r (.log op a b) ↔ checkCtors r a ∧ checkCtors r b := by
  simp only [checkCtors,ctorsHold,Bool.and_eq_true]
@[simp] theorem checkLet (x a b) : checkCtors r (.letE x a b) ↔ checkCtors r a ∧ checkCtors r b := by
  simp only [checkCtors,ctorsHold,Bool.and_eq_true]
@[simp] theorem checkIf (a b c) :
    checkCtors r (.ifE a b c) ↔ (checkCtors r a ∧ checkCtors r b) ∧ checkCtors r c := by
  simp only [checkCtors,ctorsHold,Bool.and_eq_true]
@[simp] theorem checkRec (fs a) :
    checkCtors r (.letrec fs a) ↔ (∀ f ∈ fs, checkCtors r f.2.2) ∧ checkCtors r a := by
  simp only [checkCtors,ctorsHold,Bool.and_eq_true,List.all_eq_true]

def checkRow (r : Names (Nat × Stamp)) (row : Pat × Option Expr × Expr) : Prop :=
  (∀ x, row.2.1 = some x → checkCtors r x) ∧ checkCtors r row.2.2

@[simp] theorem checkMat (a rows) :
    checkCtors r (.mat a rows) ↔ checkCtors r a ∧ ∀ row ∈ rows, checkRow r row := by
  rw [checkCtors,ctorsHold]
  simp only [Bool.and_eq_true,List.all_eq_true]
  refine and_congr_right fun _ => forall_congr' fun row => imp_congr_right fun _ => ?_
  obtain ⟨p,q,e⟩ := row
  cases q <;> simp [checkRow,checkCtors]
@[simp] theorem checkHandle (a rows) :
    checkCtors r (.handle a rows) ↔ checkCtors r a ∧ ∀ row ∈ rows, checkRow r row := by
  rw [checkCtors,ctorsHold]
  simp only [Bool.and_eq_true,List.all_eq_true]
  refine and_congr_right fun _ => forall_congr' fun row => imp_congr_right fun _ => ?_
  obtain ⟨p,q,e⟩ := row
  cases q <;> simp [checkRow,checkCtors]
@[simp] theorem checkOpen (path a) : checkCtors r (.openE path a) ↔
    ∃ o, nsOpen path r = some o ∧ checkCtors (nsAppend o r) a := by
  rw [checkCtors,ctorsHold,openModuleEq]
  cases nsOpen path r <;> simp [checkCtors]

theorem TypedList.sizes {g d es ts} (h : TypedList g d es ts) : es.length = ts.length := by
  induction es generalizing ts with
  | nil => cases h; rfl
  | cons e es ih =>
    cases h with
    | cons _ rest => exact congrArg Nat.succ (ih rest)

mutual
  theorem Typed.ctors {r : Names (Nat × Stamp)} {g d e t c} (h : Typed g d e t) (he : nsAll2 (typeCtor c) r g.c) : checkCtors r e :=
    match h with
    | .lit => checkLit _
    | .var .. => checkVar _
    | .raise _ e => (checkRaise _).mpr (e.ctors he)
    | .con _ _ es entry => (checkCon _ _).mpr ⟨by
        obtain ⟨⟨n,stamp⟩,found,_,len⟩ := he.2.1 _ _ entry
        have size := es.sizes
        simp only [specialize,List.length_map] at size
        simp only [conCheck,resolveEq]
        erw [found]
        exact size.trans len,es.ctors he⟩
    | .tuple es => (checkCon _ _).mpr ⟨trivial,es.ctors he⟩
    | .app es _ _ => (checkApp _ _).mpr (es.ctors he)
    | .fn _ e => (checkFn _ _).mpr (e.ctors he)
    | .log a b => (checkLog _ _ _).mpr ⟨a.ctors he,b.ctors he⟩
    | .ifE a b e => (checkIf _ _ _).mpr ⟨⟨a.ctors he,b.ctors he⟩,e.ctors he⟩
    | .letE a b => (checkLet _ _ _).mpr ⟨a.ctors he,b.ctors he⟩
    | .letrec fs e => (checkRec _ _).mpr ⟨fs.ctors he,e.ctors he⟩
    | .mat e _ rows => (checkMat _ _).mpr ⟨e.ctors he,rows.ctors he⟩
    | .handle e _ rows => (checkHandle _ _).mpr ⟨e.ctors he,rows.ctors he⟩
    | .typed _ _ e => (checkTyped _ _).mpr (e.ctors he)
    | .located e => (checkLocated _ _).mpr (e.ctors he)
    | .assert e _ => (checkAssert _ _).mpr (e.ctors he)
    | .openE entry e => by
      obtain ⟨o,found,rel⟩ := nsAll2.opened (q := typeCtor c ()) he (openParts entry).2.1
      exact (checkOpen _ _).mpr ⟨o,found,e.ctors (rel.append he)⟩
  theorem TypedRows.ctors {r : Names (Nat × Stamp)} {g d rows a t c} (h : TypedRows g d rows a t) (he : nsAll2 (typeCtor c) r g.c) :
      ∀ row ∈ rows, checkRow r row :=
    match h with
    | .nil => nofun
    | .cons _ _ guard e rows =>
      List.forall_mem_cons.mpr ⟨⟨fun x hx => (guard x hx).ctors he,e.ctors he⟩,rows.ctors he⟩
  theorem TypedFuns.ctors {r : Names (Nat × Stamp)} {g d fs bs c} (h : TypedFuns g d fs bs) (he : nsAll2 (typeCtor c) r g.c) :
      ∀ f ∈ fs, checkCtors r f.2.2 :=
    match h with
    | .nil => nofun
    | .cons _ e fs _ => List.forall_mem_cons.mpr ⟨e.ctors he,fs.ctors he⟩
  theorem TypedList.ctors {r : Names (Nat × Stamp)} {g d es ts c} (h : TypedList g d es ts) (he : nsAll2 (typeCtor c) r g.c) :
      ∀ e ∈ es, checkCtors r e :=
    match h with
    | .nil => nofun
    | .cons e es => List.forall_mem_cons.mpr ⟨e.ctors he,es.ctors he⟩
end

end Hol2Lean.CakeML.Ref
