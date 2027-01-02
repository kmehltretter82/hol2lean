import Hol2Lean.CakeML.ProgramLibrary

/- Certificates for the behaviours of programs, CakeML's initial state, and
   HOL4's theorems that well-typed programs never run into a type error. -/
namespace Hol2Lean.CakeML.Ref.Article.Programs.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem ending (r : Result Env Val) (how : Ending) : endsAs r how =
    let other (r : Result Env Val) := ¬r = failure (.abort .timeout) ∧ how = .success
    resultCase r (fun v => other (.val v)) fun e => errCase e (fun v => other (failure (.raise v))) fun a =>
      abortCase a (other (failure (.abort .typeError))) (other (failure (.abort .timeout))) fun e => how = .foreign e := by
  rcases r with v | _ | _ | _ | _ <;> rfl

theorem allClocks (f : Nat → A) : (fun x => ∃ k, x = f k) = setImage f univ :=
  funext fun _ => propext (exists_congr fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩)

theorem ptrFalse (s : State α) : setPtrEq (Lib.const (Lib.const (Lib.const False))) s =
    {s with ptrEq := fun _ _ => false} := by
  have h : (fun i j : Nat => @decide (Lib.const (Lib.const (Lib.const False)) (getPtrEq s) i j)
      (Classical.propDecidable _)) = fun _ _ => false :=
    funext fun _ => funext fun _ => @decide_eq_false _ (Classical.propDecidable _) id
  simp only [setPtrEq,h]

theorem anyOracles (s : State α) (env : Env) (ds : List Dec) (b : Behaviour) : programBehaves s env ds b =
    ∃ po eo, behaves (setPtrEq (Lib.const po) (setEvalOracle (Lib.const eo) s)) env ds b := by
  refine propext ⟨fun ⟨p,e,h⟩ => ⟨fun i j => p i j = true,toChoice e,?_⟩,
    fun ⟨p,e,h⟩ => ⟨fun i j => @decide (p i j) (Classical.propDecidable _),ofChoice e,h⟩⟩
  have hp : (fun i j => @decide (p i j = true) (Classical.propDecidable _)) = p :=
    funext fun i => funext fun j => Bool.decide_eq_true ..
  have same : setPtrEq (Lib.const fun i j => p i j = true) (setEvalOracle (Lib.const (toChoice e)) s) =
      {s with ptrEq := p, evalOracle := e} :=
    congr (congrArg (fun q o => ({s with ptrEq := q, evalOracle := o} : State α)) hp) (oracleRound e)
  exact same ▸ h

private def proofs : List (String × String) := [
  ("ffi_state_component_equality","rintro ⟨_,_,_⟩ ⟨_,_,_⟩; simp"), ("ffi_state_accfupds",compute),
  ("outcome_11","simp [All]"), ("outcome_distinct","simp [All]"),
  ("outcome_induction","exact fun _ ⟨a,b,c⟩ e => by cases e <;> first | exact a | exact b | exact c _"),
  ("outcome_nchotomy","intro e; cases e <;> simp"), ("outcome_case_def",compute),
  ("behaviour_11","simp [All]"), ("behaviour_distinct","simp [All]"),
  ("behaviour_induction","exact fun _ ⟨a,b,c⟩ e => by cases e <;> first | exact a _ | exact b _ _ | exact c"),
  ("behaviour_nchotomy","intro e; cases e <;> simp"), ("behaviour_case_def",compute),
  ("evaluate_prog_with_clock_def",compute),
  ("semantics_determ_def","exact ⟨fun s env ds how trace => propext (exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun r => and_congr_right fun _ => and_congr_left fun _ => iff_of_eq (ending r how)),
    fun s env ds trace => congrArg (fun s => _ ∧ LazyList.lub s trace)
      (allClocks _),fun _ _ _ => rfl⟩"),
  ("semantics_prog_def","exact anyOracles"),
  ("semantics_type_sound","exact fun _ _ _ _ _ _ _ _ _ _ ⟨run,typed,inv⟩ => typed.safe inv run"),
  ("prim_types_program_def",compute),
  ("add_to_sem_env_def","intro s env ds
  simp only [addDecs]
  rcases evaluateDecs s env ds with ⟨_,_ | _⟩ <;> rfl"),
  ("prim_sem_env_def","intro ffi; rw [ptrFalse]; rfl"),
  ("prim_tenv_def",compute),
  ("prim_type_ids_def",compute),
  ("prim_sem_env_eq","rw [initialRun,ptrFalse]; rfl"),
  ("prim_type_sound_invariants","rintro ids s env ⟨run,free⟩
  rw [initialRun] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
  exact ⟨initialCtors,initialInvariant _ fun i mem used => free i mem
    (by simpa [Lib.listSet,Lib.insert,Lib.empty] using used),initialNumbers⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  for x in [progBehaviour,progSemantics,progSoundness,progInitial] do Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Programs.Facts
