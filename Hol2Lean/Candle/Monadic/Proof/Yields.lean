import Hol2Lean.Candle.Monadic.Proof.Rules

/- A small program logic for kernel operations that do not change the state.
   Safe is the special case where the result is a theorem. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_typeof h_type_CASE h_term_CASE)

/-- Every run from s keeps the state, and a successful result satisfies P. -/
def Yields (s : H_hol_refs) (m : M H_hol_refs α H_hol_exn) (P : α → Prop) :=
  ∀ r s', m s = (r,s') → s' = s ∧ ∀ a, r = .success a → P a

theorem Yields.fail {s} {P : α → Prop} (msg) : Yields s (h_raise_Failure msg) P :=
  fun _ _ e => ⟨(congrArg Prod.snd e).symm,fun _ h => nomatch (congrArg Prod.fst e).trans h⟩

theorem Yields.ret {s} {P : α → Prop} {a} (ok : P a) : Yields s (stExReturn a) P :=
  fun _ _ e => ⟨(congrArg Prod.snd e).symm,fun _ h =>
    Exc.success.inj ((congrArg Prod.fst e).trans h) ▸ ok⟩

theorem Yields.step {s} {m : M H_hol_refs α H_hol_exn} {a} {f : α → M H_hol_refs β H_hol_exn}
    {P : β → Prop} (run : m s = (.success a,s)) (rest : Yields s (f a) P) :
    Yields s (stExBind m f) P :=
  fun r s' e => rest r s' ((bindSuccess (op := m) run f).symm.trans e)

theorem Yields.bind {s} {m : M H_hol_refs α H_hol_exn} {f : α → M H_hol_refs β H_hol_exn}
    {P : α → Prop} {Q : β → Prop} (first : Yields s m P) (rest : ∀ a, P a → Yields s (f a) Q) :
    Yields s (stExBind m f) Q := by
  intro r s' run
  match e : m s with
  | (.success a,t) =>
    obtain ⟨same,ok⟩ := first _ _ e
    subst same
    exact Yields.step e (rest a (ok a rfl)) r s' run
  | (.failure x,t) =>
    obtain ⟨same,_⟩ := first _ _ e
    subst same
    have stop := (by rw [stExBind, e] : stExBind m f t = (.failure x,t)).symm.trans run
    exact ⟨(congrArg Prod.snd stop).symm,fun _ h => nomatch (congrArg Prod.fst stop).trans h⟩

theorem Yields.choose {s} {p : Prop} {yes no : M H_hol_refs α H_hol_exn} {P : α → Prop}
    (ok : p → Yields s yes P) (other : ¬p → Yields s no P) : Yields s (cond p yes no) P := by
  by_cases h : p
  · rw [cond, ite_eq_left h]; exact ok h
  · rw [cond, ite_eq_right h]; exact other h

theorem Yields.mono {s} {m : M H_hol_refs α H_hol_exn} {P Q : α → Prop}
    (h : Yields s m P) (sub : ∀ a, P a → Q a) : Yields s m Q :=
  fun r s' e => let k := h r s' e; ⟨k.1,fun a z => sub a (k.2 a z)⟩

/-- A known final result settles both parts of the contract. -/
theorem Yields.exact {s} {m : M H_hol_refs α H_hol_exn} {P : α → Prop} {a}
    (run : m s = (.success a,s)) (ok : P a) : Yields s m P :=
  fun _ _ e => let h := run.symm.trans e
    ⟨(congrArg Prod.snd h).symm,fun _ z => Exc.success.inj ((congrArg Prod.fst h).trans z) ▸ ok⟩

/-- Turning a failure into another failure is invisible to the contract. -/
theorem Yields.tried [Nonempty α] [Nonempty β] {s} {f : α → M H_hol_refs β H_hol_exn} {x msg} {P : β → Prop}
    (h : Yields s (f x) P) : Yields s (h_try f x msg) P := by
  intro r s' run
  rw [Monadic.Facts.try_def α β, otherwiseM] at run
  match e : f x s with
  | (.success a,t) =>
    rw [e] at run
    exact h r s' (e.trans run)
  | (.failure x,t) =>
    rw [e] at run
    have same := (h _ _ e).1
    subst same
    exact Yields.fail msg r s' run

end Hol2Lean.Candle.Monadic.Proof
