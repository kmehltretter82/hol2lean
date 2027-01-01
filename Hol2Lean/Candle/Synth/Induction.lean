import Hol2Lean.Candle.Synth.Termination

/- The same measures also prove the exported function induction principles.
   HOL4 states these curried, with a premise for each guarded call. -/
namespace Hol2Lean.Candle.Synth
open Faithful Standard

theorem ind2 (f : α × β → Nat) (P : α → β → Prop)
    (step : ∀ a b, (∀ x y, f (x,y) < f (a,b) → P x y) → P a b) (a b) : P a b :=
  (measure f).wf.induction (C := fun z => P z.1 z.2) (a,b)
    fun (a,b) ih => step a b fun x y => ih (x,y)

theorem ind3 (f : α × β × γ → Nat) (P : α → β → γ → Prop)
    (step : ∀ a b c, (∀ x y z, f (x,y,z) < f (a,b,c) → P x y z) → P a b c) (a b c) : P a b c :=
  (measure f).wf.induction (C := fun z => P z.1 z.2.1 z.2.2) (a,b,c)
    fun (a,b,c) ih => step a b c fun x y z => ih (x,y,z)

def inductionProofs (p : Definitions.Plan) : List (String × String) :=
  p.defs.filterMap fun d => do
    let m ← d.measure
    let name := (d.fact.dropEnd 4).toString ++ "_ind"
    match name with
      | "tyvars_ind" => return (name, "exact fun P h => type_induct h.1 h.2")
      | "type_ok_ind" | "TYPE_SUBST_ind" =>
        return (name, "exact fun P h i => type_induct (h.1 i) (h.2 i)")
      | "ORDAV_ind" =>
        return (name, "intro P h e
  induction e with
  | nil => exact h.1
  | cons p e ih => exact fun s t => h.2 _ _ _ _ _ fun _ => ih s t")
      | _ => pure ()
    let head := match name with
      | "INST_CORE_ind" => s!"apply ind3 {m} P
  intro e i t ih
  cases t
  · exact h.1 _ _ _ _
  · exact h.2.1 _ _ _ _
  case' Comb => apply h.2.2.1
  case' Abs => apply h.2.2.2"
      | "ORDA_ind" => s!"apply ind3 {m} P\n  intro e a b ih\n  apply h"
      | _ => s!"apply ind2 {m} P\n  intro a b ih\n  apply h"
    return (name, "intro P h\n  " ++ head ++ "
  repeat' apply And.intro
  all_goals try simp only [All, Imp, Prod.mk.injEq, and_imp]
  all_goals intros
  all_goals apply ih
  all_goals subst_vars
  all_goals simp only [uncurry, compose, h_term_size, h_sizeof, renameSize, listSize, add_eq, id, bit1, bit2]
  all_goals omega")

end Hol2Lean.Candle.Synth
