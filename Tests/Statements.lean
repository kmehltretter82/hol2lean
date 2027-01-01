import Hol2Lean.Parmove.Statement

/- Controls for statement translation: wrong Lean definitions, wrong emitted
   text, missing definitions, and propositions that are stated but not proved. -/
namespace Hol2Lean.Parmove.Inputs.Controls
open Lean Elab Command Classical
open scoped Hol2Lean.Replay

def space : Name := `Hol2Lean.Parmove.Inputs.Library.Table
def raw : List String := ["path_def_primitive", "pmov_def_primitive"]
def others (target : String) : List String :=
  (Library.definitions.names.splitOn "\n").filter fun n => n != target && !n.isEmpty

def swap (constant lean : String) (l : List (String × String)) : List (String × String) :=
  l.map fun (k, v) => if k == constant then (k, lean) else (k, v)

def rejects (what : String) (expected : String) (x : CommandElabM Unit) : CommandElabM Unit := do
  let saved ← get
  let error ← try x; pure none catch e => pure (some (← e.toMessageData.toString))
  let logged := (← get).messages.toList.filter (·.severity == .error)
  let logged ← logged.mapM (·.data.toString)
  set saved
  let errors := error.toList ++ logged
  unless errors.any fun e => (e.splitOn expected).length > 1 do
    throwError "{what}: expected an error with {repr expected}, got {errors}"

/- Propositions that are stated but not proved. -/
namespace Stated
set_option linter.all false in
run_cmd do
  let T ← ofExcept (Library.table.table space)
  Statements.stateAll Library.definitions T (skip := raw)
  Statements.stateAll Library.correctness T
end Stated

-- The stated propositions are exactly what the theorems prove.
example : Stated.parmove_correct := @Statement.parmove_correct
example : Stated.fstep_def := @Faithful.fstep_def
-- The source term is true, by a theorem that does not mention the emitted text.
example : Meaning.Holds Library.Table.table Stated.parmove_correct.source := Statement.parmove_correct.holds

run_cmd do
  let .defnInfo d ← getConstInfo ``Stated.parmove_correct | throwError "expected a definition"
  unless d.type == .sort .zero do throwError "expected a proposition"

/- Wrong Lean definitions. -/

/-- Distinct sources where HOL4 asks for distinct destinations. -/
def badWindmill (moves : List (α × α)) : Prop := (moves.map Prod.snd).Nodup
/-- Emits the last move of a cycle without going through the temporary. -/
noncomputable def badFstep (st : State α) : State α :=
  match st with
  | ([], (d, s) :: b, l) => ([], b, (d, s) :: l)
  | st => Parmove.fstep st
/-- The first binding wins, where in HOL4 the last one does. -/
noncomputable def badUpdateList (f : α → β) (l : List (α × β)) : α → β := l.foldr (fun p f => update p.1 p.2 f) f

def wrongMeanings : List (String × String) :=
  swap "HOL4.parmoveDefs.windmill" "badWindmill" <| swap "HOL4.parmoveDefs.fstep" "badFstep" <|
    swap "HOL4.misc.UPDATE_LIST" "badUpdateList" Library.meanings
def wrong : Statements.Symbols := {Library.table with constants := wrongMeanings}

namespace Wrong
set_option linter.all false in
run_cmd do
  Statements.defineTable wrong
  let T ← ofExcept (wrong.table (← getCurrNamespace))
  for n in ["windmill_def", "fstep_def"] do
    Statements.stateAll Library.definitions T (skip := others n)
  Statements.stateAll Library.library T
    (skip := (Library.library.names.splitOn "\n").filter fun n => n != "misc_UPDATE_LIST_THM" && !n.isEmpty)
end Wrong

-- HOL4's equations are false for them.
example : ¬Wrong.windmill_def.{0} := by
  intro h
  have := h Nat [(1, 1), (1, 2)]
  simp [badWindmill] at this

example : ¬Wrong.fstep_def.{0} := by
  intro h
  have := h Nat ([], [(some 1, some 2), (some 2, some 1)], [])
  simp [badFstep, pairCase, listCase, splitAt, cond, null, letIn, uncurry, snoc, last] at this

example : ¬Wrong.misc_UPDATE_LIST_THM.{0, 0} := by
  intro h
  have := congrFun ((h Nat Nat fun _ => 0).2 (1, 1) [(1, 2)]) 1
  simp [badUpdateList, update] at this

/- Wrong emitted text. The renderer uses another Lean name than the table. -/
def misrender (constant lean target : String) : CommandElabM Unit := do
  let T ← ofExcept (Library.table.table space)
  let constants := T.interp.constants.map fun (n, t, l) => if n == constant then (n, t, lean) else (n, t, l)
  Statements.stateAll Library.definitions {T with interp := {T.interp with constants}} (skip := others target)

namespace Misrendered
set_option linter.all false in
run_cmd do
  let saved ← get
  misrender "HOL4.parmoveDefs.fstep" "fstep" "fstep_def"
  set saved
  let kernel := "(kernel)"
  rejects "conjunction for disjunction" kernel (misrender "HOL4.bool.\\\\/" "And" "step_cases")
  rejects "wrong fstep" kernel (misrender "HOL4.parmoveDefs.fstep" "badFstep" "fstep_def")
  rejects "wrong relation" kernel (misrender "HOL4.parmoveDefs.step" "DStep" "step_rules")
end Misrendered

/- A table entry without a definition from HOL4. -/
run_cmd do
  let T ← ofExcept (Library.table.table space)
  let check := fun arts => Alignment.audit T arts Statement.requirements
  rejects "definitions left out" "missing obligation step_rules"
    (check (Statement.articles.filter (·.label != "parmoveDefs")))
  rejects "library left out" "missing obligation bool_SELECT_AX"
    (check (Statement.articles.filter (·.label != "parmoveLibrary")))
  let (stated, report) ← Alignment.inspect T
    ⟨"parmoveDefs", Library.definitions, `Hol2Lean.Parmove.Inputs.Controls.Stated, raw⟩
  let pending ← ofExcept (report.getObjValAs? (List String) "outstanding")
  unless pending.length == 21 && pending.contains "step_ind" do throwError "incorrect outstanding facts"
  rejects "statement without proof" "unproved obligation step_ind"
    (ofExcept (Alignment.validate (.specification "HOL4.parmoveDefs.step" ["step_ind"]) stated))
  let (proved, _) ← Alignment.inspect T
    ⟨"parmoveDefs", Library.definitions, `Hol2Lean.Parmove.Inputs.Faithful, raw⟩
  rejects "unrelated theorem" "does not mention"
    (ofExcept (Alignment.validate (.specification "HOL4.parmoveDefs.windmill" ["step_ind"]) proved))

end Hol2Lean.Parmove.Inputs.Controls
