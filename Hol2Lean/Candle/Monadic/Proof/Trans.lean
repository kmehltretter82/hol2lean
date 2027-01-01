import Hol2Lean.Candle.Monadic.Proof.Equations

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_typeof h_equation h_proves h_term_CASE)

abbrev Op := M H_hol_refs H_thm H_hol_exn

/-- Every run from s keeps the state, and a successful result is derivable. -/
def Safe (c : Ctx) (s : H_hol_refs) (op : Op) :=
  ∀ r s', op s = (r,s') → s' = s ∧ ∀ th, r = .success th → h_THM c th

def Correct (c : Ctx) (op : Op) := ∀ s, Safe c s op

private noncomputable def failure : Op := h_raise_Failure (lit "TRANS")

theorem failedWith {c} (msg : MLString) : Correct c (h_raise_Failure msg) :=
  fun _ _ _ e => ⟨(congrArg Prod.snd e).symm,fun _ h =>
    nomatch (congrArg Prod.fst e).trans h⟩

theorem returned {c t} (ok : h_THM c t) : Correct c (stExReturn t) :=
  fun _ _ _ e => ⟨(congrArg Prod.snd e).symm,fun _ h =>
    Exc.success.inj ((congrArg Prod.fst e).trans h) ▸ ok⟩

private theorem failed {c} : Correct c failure := failedWith _

theorem guardOk {c op msg} {p : Prop} (yes : p → Correct c op) :
    Correct c (cond p op (h_raise_Failure msg)) := by
  by_cases h : p
  · rw [cond, ite_eq_left h]; exact yes h
  · rw [cond, ite_eq_right h]; exact failedWith _

/-- Run a step with a known result, such as a type inspection. -/
theorem Safe.step {c s} {m : M H_hol_refs α H_hol_exn} {a : α} {f : α → Op}
    (run : m s = (.success a,s)) (rest : Safe c s (f a)) : Safe c s (stExBind m f) :=
  fun r s' e => rest r s' ((bindSuccess (op := m) run f).symm.trans e)

/-- Compose two operations. A failure of the first is the final result. -/
theorem Safe.bind {c s} {op : Op} {f : H_thm → Op} (first : Safe c s op)
    (rest : ∀ th, h_THM c th → Safe c s (f th)) : Safe c s (stExBind op f) := by
  intro r s' run
  match e : op s with
  | (.success th,t) =>
    obtain ⟨same,ok⟩ := first _ _ e
    subst same
    exact Safe.step e (rest th (ok th rfl)) r s' run
  | (.failure x,t) =>
    obtain ⟨same,_⟩ := first _ _ e
    subst same
    have stop := (by rw [stExBind, e] : stExBind op f t = (.failure x,t)).symm.trans run
    exact ⟨(congrArg Prod.snd stop).symm,fun _ h => nomatch (congrArg Prod.fst stop).trans h⟩

theorem Safe.choose {c s} {p : Prop} {yes no : Op} (ok : p → Safe c s yes)
    (other : ¬p → Safe c s no) : Safe c s (cond p yes no) := by
  by_cases h : p
  · rw [cond, ite_eq_left h]; exact ok h
  · rw [cond, ite_eq_right h]; exact other h

/-- HOL4 compiles the "=" pattern to tests on the bytes of the name. -/
theorem matchName {α : Type _} (s : List UInt8) (yes no : α) :
    listCase s no (fun b t => cond (b = UInt8.ofNat (id (bit1 (bit2 (bit2 (bit2 (bit2 0)))))))
        (listCase t yes fun _ _ => no) no) =
    cond (MLString.implode s = lit "=") yes no := by
  change _ = cond (MLString.implode s = MLString.implode [61]) yes no
  rcases s with _ | ⟨b,_ | ⟨a,t⟩⟩
  · simp [listCase, cond]
  · change cond (b = 61) yes no = _
    simp
  · simp [listCase, cond]

private theorem combine {c l r a b x m n z}
    (p : h_THM c (.Sequent l (.Comb (.Comb (.Const (lit "=") a) x) m)))
    (q : h_THM c (.Sequent r (.Comb (.Comb (.Const (lit "=") b) n) z)))
    (mid : h_aconv m n) :
    h_THM c (.Sequent (h_term_union l r) (.Comb (.Comb (.Const (lit "=") a) x) z)) := by
  let hp := (theoremTerms c _ _ p).2
  let hq := (theoremTerms c _ _ q).2
  let std := (sequentTyped (j := (theoryOf c,l)) (t := .Comb (.Comb (.Const (lit "=") a) x) m) p).1.2.2
  have ea := eqHead (c := c) (a := a) (x := x) std hp.1
  have eb := eqHead (c := c) (a := b) (x := n) std hq.1
  have conv := (aconvEq (c := c) (x := m) (y := n) hp.2.1 hq.1.2.1).mp mid
  subst a b
  rw [unionEq]
  exact transEquation (c := c) (l := l) (r := r) (x := x) (z := z) p q conv

private theorem transCorrect {c l r u v} (p : h_THM c (.Sequent l u)) (q : h_THM c (.Sequent r v)) :
    Correct c (h_TRANS (.Sequent l u) (.Sequent r v)) := by
  cases u <;> try exact failed
  case Comb f m =>
    cases v <;> try exact failed
    case Comb g z =>
      cases g <;> try exact failed
      case Comb h n =>
        cases h <;> try exact failed
        case Const k b =>
          rw [Monadic.Facts.TRANS_def]
          simp only [pairCase, h_term_CASE, nameCase, letIn, matchName]
          apply guardOk
          intro name
          change k = lit "=" at name
          subst k
          cases f <;> try exact failed
          case Comb head x =>
            cases head <;> try exact failed
            case Const i a =>
              apply guardOk
              intro name
              change i = lit "=" at name
              subst i
              exact guardOk fun mid => returned (combine p q mid)

theorem transDerivable {c t u s r s'} (p : h_THM c t) (q : h_THM c u)
    (run : h_TRANS t u s = (r,s')) :
    s' = s ∧ ∀ th, r = .success th → h_THM c th := by
  cases t; cases u
  exact transCorrect p q s r s' run

/-- The successful branch uses the kernel's union and the original left
    operand. Terms that fail the middle comparison raise TRANS. -/
theorem transOnEquations (l r x m n z) :
    h_TRANS (.Sequent l (h_equation x m)) (.Sequent r (h_equation n z)) =
      cond (h_aconv m n)
        (stExReturn (.Sequent (h_term_union l r) (h_equation x z)))
        (h_raise_Failure (lit "TRANS")) := by
  let ok : Op := stExReturn (.Sequent (h_term_union l r) (h_equation x z))
  change cond ((61 : UInt8) = 61) (cond ((61 : UInt8) = 61)
    (cond (h_aconv m n) ok failure) failure) failure = _
  rw [cond, ite_eq_left rfl, cond, ite_eq_left rfl]
  rfl

end Hol2Lean.Candle.Monadic.Proof
