import Hol2Lean.Lib

/- HOL4 stores the same facts for every datatype. These tactics prove them for
   any Lean inductive type without nested recursion. -/
namespace Hol2Lean

structure Datatype where
  /-- Theory and type name in HOL4's fact names, such as `term`. -/
  hol : String
  /-- The Lean type, its case function and its number of constructors. -/
  lean : String
  case : String
  constructors : Nat

def Datatype.proofs (d : Datatype) : List (String × String) :=
  let fs := String.join ((List.range d.constructors).map (s!" f{·}"))
  let simple := [
    ("11", "simp [All]"),
    ("distinct", "simp [All]"),
    ("nchotomy", "intro x\n  cases x <;> simp"),
    ("induction", "intro P h x\n  induction x <;> simp_all [All, Imp]"),
    ("case_def", s!"simp [All, {d.case}]"),
    ("case_cong", s!"intro x y\n  repeat intro _\n  rename_i h\n  obtain ⟨rfl, h⟩ := h\n  cases x <;> simp_all [All, Imp, {d.case}]"),
    ("case_eq", s!"cases _v0 <;> simp [{d.case}, and_assoc]"),
    ("Axiom", s!"intro{fs}
  refine ⟨fun x => @{d.lean}.rec (fun _ => _){fs} x, ?_⟩
  simp only [All]
  repeat' apply And.intro
  all_goals intros; first | rfl | trivial")]
  ("datatype_" ++ d.hol, "trivial") :: simple.map fun (n, t) => (d.hol ++ "_" ++ n, t)

end Hol2Lean
