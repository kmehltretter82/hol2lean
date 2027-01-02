import Hol2Lean.CakeML.MatchProof
import Hol2Lean.CakeML.EvalSound

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem reorderEq (names : List MLString) (b : Binds Val) : reorderAll names b = reorder names b := by
  simp only [reorderAll,reorder,searchEq]

/-- The translation decides conditions classically. -/
theorem iteCond {p : Prop} [Decidable p] (x y : A) : (if p then x else y) = cond p x y := by
  by_cases h : p <;> simp [cond,h]

section
variable (e : Names (Nat × Stamp)) (s : Memory Val) (b : Binds Val)

theorem matchLit (l r : Literal) : pmatch e s (.lit l) (.lit r) b =
    cond (l = r) (.hit b) (cond (litSame l r) .miss .wrong) := by
  rw [pmatch,litCompareEq]
  by_cases h : l = r
  · simp only [h,cond,ite_true]
  · by_cases same : litSame l r <;> simp only [h,same,cond,ite_true,ite_false]

theorem matchCon (k ps tag) (vs : List Val) : pmatch e s (.con (some k) ps) (.con (some tag) vs) b =
    optionCase (nsLookup e k) .wrong fun p => pairCase p fun n own =>
      cond (sameType own tag ∧ List.length ps = n)
        (cond (sameCtor own tag) (cond (List.length vs = n) (pmatchList e s ps vs b) .wrong) .miss) .wrong := by
  rw [pmatch,resolveEq]
  rcases nsLookup e k with _|⟨n,own⟩
  · rfl
  · simp only [iteCond]
    rfl

theorem matchTuple (ps) (vs : List Val) : pmatch e s (.con none ps) (.con none vs) b =
    cond (List.length ps = List.length vs) (pmatchList e s ps vs b) .wrong := by
  rw [pmatch,iteCond]

theorem matchRef (p x n) : pmatch e s (.ref p) (.loc x n) b =
    optionCase (CakeML.lookup n s) .wrong fun c =>
      cellCase c (fun v => pmatch e s p v b) (fun _ => .wrong) (fun _ => .wrong) fun _ _ => .wrong := by
  rw [pmatch]
  rcases CakeML.lookup n s with _|c <;> try rfl
  cases c <;> rfl

theorem matchOr (p q) (v : Val) : pmatch e s (.or p q) v b =
    cond ((patNames p).Perm (patNames q))
      (pairCase (pmatch e s p v b,pmatch e s q v []) fun x y =>
        matchCase x
          (matchCase y .miss .wrong fun c => .hit (reorderAll (patNames p) c ++ b))
          .wrong
          fun c => matchCase y (.hit c) .wrong fun _ => .hit c) .wrong := by
  rw [pmatch]
  by_cases h : (patNames p).Perm (patNames q) <;> simp only [h,cond,ite_true,ite_false,reorderEq]
  cases pmatch e s p v b <;> cases pmatch e s q v [] <;> rfl

theorem matchCons (p ps) (v : Val) (vs : List Val) : pmatchList e s (p::ps) (v::vs) b =
    matchCase (pmatch e s p v b)
      (matchCase (pmatchList e s ps vs b) .miss .wrong fun _ => .miss) .wrong
      fun c => pmatchList e s ps vs c := by
  rw [pmatchList]
  cases pmatch e s p v b <;> try rfl
  simp only [matchCase]
  cases pmatchList e s ps vs b <;> rfl
end

private def runtime : List (String × String) := [
  ("lit_same_type_def","intro a b
  cases a <;> cases b <;> rfl"),
  ("same_ctor_def",compute), ("bind_exn_v_def",compute),
  ("reorder_bindings_def",compute),
  ("pmatch_def","repeat' apply And.intro
  all_goals first
    | (simp only [All]; intros; rfl)
    | (simp [All,pmatch]; done)
    | (simp [All,pmatchList]; done)
    | exact fun s r l e b => matchLit e s b l r
    | exact fun vs tag s ps k e b => matchCon e s b k ps tag vs
    | exact fun vs s ps e b => matchTuple e s b ps vs
    | exact fun x s p n e b => matchRef e s b p x n
    | exact fun v s q p e b => matchOr e s b p q v
    | exact fun vs v s ps p e b => matchCons e s b p ps v vs"),
  ("can_pmatch_all_def","constructor
  · intro e s v
    exact propext ⟨fun _ => trivial,fun _ => nofun⟩
  · intro e s p ps v
    apply propext
    simp only [canMatch,List.forall_mem_cons,cond]
    cases pmatch e s p v [] <;> simp [Match.sane]")] ++
  Datatype.proofs ⟨"match_result","Match","matchCase",3⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [matchRuntime] do
    Statements.proveAll x T runtime

private def evaluation : List (String × String) := [
  ("match_evaluate_mat","intro s env e rows
  rw [single,evalMat,single]
  rcases evalOne e s env with ⟨t,v|err⟩ <;> try rfl
  simp only [andThen,iteCond]
  simp only [pairCase,resultCase,listResult,hd]
  by_cases h : canMatch env.c t.refs (rows.map Prod.fst) v <;> simp only [h,cond,ite_true,ite_false] <;> rfl"),
  ("match_evaluate_handle","intro s env e rows
  rw [single,evalHandle,single]
  rcases evalOne e s env with ⟨t,v|v|a⟩ <;> try rfl
  simp only [raiseOr]
  simp only [pairCase,resultCase,errCase,listResult,failure]
  by_cases h : canMatch env.c t.refs (rows.map Prod.fst) v <;> simp only [h,cond,ite_true,ite_false] <;> rfl"),
  ("match_evaluate_annotation","constructor
  · intro s env e t
    rw [single,evalTyped,single]
  · intro s env e l
    rw [single,evalLocated,single]"),
  ("match_rows_nil","intro s env v x
  rw [evaluateMatch,rowsNil]
  rfl"),
  ("match_rows_cons","intro s env v p guard e rows x
  cases guard with
  | none =>
    rw [evaluateMatch,rowsPlain]
    by_cases nd : (patNames p).Nodup <;> simp only [nd,cond,ite_true,ite_false]
    · cases pmatch env.c s.refs p v [] <;> first | rfl | exact (single _ _ _).symm
    · rfl
  | some q =>
    rw [evaluateMatch,rowsGuard]
    by_cases nd : (patNames p).Nodup <;> simp only [nd,cond,ite_true,ite_false]
    · rcases pmatch env.c s.refs p v [] with _|_|b <;> try rfl
      simp only [matchCase,optionCase]
      rw [show setVars (const (nsAppend (fromList b) env.v)) env = extend b env from rfl,single]
      rcases evalOne q s (extend b env) with ⟨t,w|err⟩ <;> try rfl
      have yes := asBoolEq w true
      have no := asBoolEq w false
      simp only [ite_true,Bool.false_eq_true,ite_false] at yes no
      simp only [andThen,pairCase,resultCase,listResult,hd,boolV,cond,ite_true,ite_false,← yes,← no]
      rcases asBool w with _|_|_
      · simp [failure]
      · by_cases h : canMatch env.c t.refs (rows.map Prod.fst) v <;> simp [h,failure] <;> rfl
      · simp [single]
        rfl
    · rfl")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [matchEvaluation] do
    Statements.proveAll x T evaluation

private def soundness : List (String × String) := [
  ("pat_type_sound","constructor
  · rintro e s p v b g c tb t bs m n ⟨ok,he,hv,hp,hs,hb⟩
    exact hp.sound ok he hs hv hb
  · rintro e s ps vs b g c tb bs ts m n ⟨ok,he,hv,hp,hs,hb⟩
    exact hp.sound ok he hs hv hb"),
  ("exp_type_sound","constructor
  · rintro s env es r s' g d ts n m ⟨run,hg,hd,ok,z,he,hs,values,typed⟩
    cases evaluateSound (d := d) (n := n) ok ⟨hg,hd,z⟩ hs he values typed
    case success f s'' vs ext out nt ne eq vals _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
      exact ⟨f,out,ext,nt,ne,vals⟩
    case raised f s'' v ext out nt ne eq hv _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
      exact ⟨f,out,ext,nt,ne,hv⟩
    case stopped f s'' a ext out nt ne fine eq _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (run.symm.trans eq)
      exact ⟨f,out,ext,nt,ne,by cases a <;> first | trivial | exact (fine rfl).elim⟩
  · rintro s env v rows x r s' g d a t n m ⟨run,hg,hd,ok,z,he,hs,hv,hx,typed⟩
    unfold evaluateMatch at run
    cases evaluateMatchSound (d := d) ok ⟨hg,hd,z⟩ hs he hv hx typed
    case success f s'' w ext out nt ne eq hw _ =>
      rw [eq] at run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
      exact ⟨f,out,ext,nt,ne,more hw⟩
    case raised f s'' w ext out nt ne eq hw _ =>
      rw [eq] at run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
      exact ⟨f,out,ext,nt,ne,hw⟩
    case stopped f s'' a ext out nt ne fine eq _ =>
      rw [eq] at run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
      exact ⟨f,out,ext,nt,ne,by cases a <;> first | trivial | exact (fine rfl).elim⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [matchSoundness] do
    Statements.proveAll x T soundness

end Hol2Lean.CakeML.Ref.Article.Facts
