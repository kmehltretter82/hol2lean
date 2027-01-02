import Hol2Lean.CakeML.ProgramTable

/- Certificates for lazy lists, the syntax of declarations, the two kinds of
   state, and behaviours. -/
namespace Hol2Lean.CakeML.Ref.LazyList
variable {A B : Type _} {x y : A} {a b : LazyList A}

theorem consEq : cons x a = cons y b ↔ x = y ∧ a = b :=
  ⟨fun h => ⟨Option.some.inj (congrArg (nth · 0) h),ext fun n => congrArg (nth · (n + 1)) h⟩,
    fun h => h.1 ▸ h.2 ▸ rfl⟩

theorem consNe : cons x a ≠ nil := fun h => by cases congrArg (nth · 0) h

theorem cases (l : LazyList A) : l = nil ∨ ∃ x t, l = cons x t := by
  cases h : l.nth 0 with
  | none => exact .inl (ext fun n => n.rec h fun n ih => l.closed n ih)
  | some x => exact .inr ⟨x,l.tail,ext fun | 0 => h | _ + 1 => rfl⟩

/-- The element `n` of the list that `f` produces from a seed. -/
def step (f : A → Option (A × B)) : Nat → A → Option B
  | 0, x => (f x).map Prod.snd
  | n + 1, x => (f x).bind fun p => step f n p.1

theorem stepClosed {f : A → Option (A × B)} : ∀ n x, step f n x = none → step f (n + 1) x = none
  | 0, x, h => by
    cases e : f x with
    | none => simp [step,e]
    | some p => simp [step,e] at h
  | n + 1, x, h => by
    cases e : f x with
    | none => simp [step,e]
    | some p =>
      simp only [step,e,Option.bind_some] at h ⊢
      exact stepClosed n p.1 h

def unfold (f : A → Option (A × B)) (x : A) : LazyList B := ⟨fun n => step f n x,fun n => stepClosed n x⟩

theorem unfoldUnique (f : A → Option (A × B)) : Article.Programs.existsUnique fun g : A → LazyList B =>
    ∀ x, g x = Lib.optionCase (f x) nil fun p => Lib.pairCase p fun a b => cons b (g a) := by
  refine ⟨⟨unfold f,fun x => ext fun n => ?_⟩,fun g h ⟨hg,hh⟩ => funext fun x => ext fun n => ?_⟩
  · cases e : f x <;> cases n <;> simp [unfold,step,e,Lib.optionCase,Lib.pairCase,nil,cons]
  · induction n generalizing x with
    | zero =>
      rw [hg,hh]
      cases f x <;> rfl
    | succ n ih =>
      rw [hg,hh]
      cases f x with
      | none => rfl
      | some p => exact ih p.1

theorem ofListEq : ∀ {xs ys : List A}, ofList xs = ofList ys ↔ xs = ys
  | [], [] => by simp
  | [], _::_ => ⟨fun h => (consNe h.symm).elim,nofun⟩
  | _::_, [] => ⟨fun h => (consNe h).elim,nofun⟩
  | _::_, _::_ => by simp only [ofList,consEq,ofListEq,List.cons.injEq]

theorem toListOf (xs : List A) : toList (ofList xs) = some xs := by
  have h : ∃ ys, ofList xs = ofList ys := ⟨xs,rfl⟩
  rw [toList,dite_eq_left h]
  exact congrArg some (ofListEq.mp h.choose_spec).symm

theorem toListNone (h : ¬∃ xs, a = ofList xs) : toList a = none := by rw [toList,dite_eq_right h]

theorem finite : ∀ {n} {a : LazyList A}, a.nth n = none → ∃ xs, a = ofList xs
  | 0, a, h => (cases a).elim (fun e => ⟨[],e⟩) fun ⟨x,t,e⟩ => by subst e; cases h
  | n + 1, a, h => (cases a).elim (fun e => ⟨[],e⟩) fun ⟨x,t,e⟩ => by
    subst e
    exact (finite (n := n) h).elim fun xs e => ⟨x::xs,congrArg (cons x) e⟩

theorem toListCons (x : A) (l : LazyList A) : toList (cons x l) = (toList l).map (x :: ·) := by
  by_cases h : ∃ xs, l = ofList xs
  · obtain ⟨xs,rfl⟩ := h
    exact (toListOf (x::xs)).trans (congrArg (Option.map (x :: ·)) (toListOf xs)).symm
  · rw [toListNone h,toListNone]
    · rfl
    · rintro ⟨_ | ⟨y,ys⟩,e⟩
      · exact consNe e
      · exact h ⟨ys,(consEq.mp e).2⟩

theorem beforeNil : before nil a := nofun
theorem beforeCons : before (cons x a) (cons y b) ↔ x = y ∧ before a b :=
  ⟨fun h => ⟨(Option.some.inj (h 0 x rfl)).symm,fun n => h (n + 1)⟩,
    fun ⟨e,h⟩ => fun | 0, _, k => e ▸ k | n + 1, z, k => h n z k⟩
theorem beforeEnd : ¬before (cons x a) nil := fun h => by cases h 0 x rfl

theorem beforeTake : ∀ {xs : List A} {b}, before (ofList xs) b ↔ take xs.length b = some xs
  | [], _ => iff_of_true beforeNil rfl
  | x::xs, b => by
    rcases cases b with rfl | ⟨y,t,rfl⟩
    · exact iff_of_false beforeEnd nofun
    · refine beforeCons.trans ((and_congr_right fun _ => beforeTake).trans ?_)
      change _ ↔ (take xs.length t).map (y :: ·) = some (x::xs)
      cases take xs.length t <;> simp [and_comm,eq_comm]

theorem beforePrefix : ∀ {xs ys : List A}, before (ofList xs) (ofList ys) ↔ xs <+: ys
  | [], _ => iff_of_true beforeNil (List.nil_prefix)
  | _::_, [] => iff_of_false beforeEnd (by simp)
  | _::_, _::_ => beforeCons.trans ((and_congr_right fun _ => beforePrefix).trans List.cons_prefix_cons.symm)

/-- HOL4's definition of the order looks at finite and infinite lists separately. -/
theorem beforeCases (a b : LazyList A) : before a b = Lib.optionCase (toList a) (a = b) fun xs =>
    Lib.optionCase (toList b) (take xs.length b = some xs) fun ys => xs <+: ys := by
  by_cases ha : ∃ xs, a = ofList xs
  · obtain ⟨xs,rfl⟩ := ha
    rw [toListOf]
    by_cases hb : ∃ ys, b = ofList ys
    · obtain ⟨ys,rfl⟩ := hb
      rw [toListOf]
      exact propext beforePrefix
    · rw [toListNone hb]
      exact propext beforeTake
  · rw [toListNone ha]
    refine propext ⟨fun h => ext fun n => ?_,fun h => h ▸ fun _ _ => id⟩
    cases e : a.nth n with
    | none => exact (ha (finite e)).elim
    | some x => exact (h n x e).symm

end Hol2Lean.CakeML.Ref.LazyList

namespace Hol2Lean.CakeML.Ref.Article.Programs.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem setComp (p : A → Prop) : comprehension (fun x => (x,p x)) = p := funext fun x => propext
  ⟨fun ⟨_,h⟩ => by obtain ⟨rfl,h⟩ := Prod.mk.inj h; exact cast h trivial,
    fun h => ⟨x,congrArg (Prod.mk x) (eq_true h).symm⟩⟩

theorem prefixCases (x : A) (xs ys : List A) :
    ((x::xs) <+: ys) = Lib.listCase ys False fun y zs => x = y ∧ xs <+: zs := by
  cases ys with
  | nil => simp [Lib.listCase]
  | cons y ys => exact propext List.cons_prefix_cons

theorem mapOption (h : A → B) (o : Option A) : o.map h = Lib.optionCase o none fun x => some (h x) := by
  cases o <;> rfl

theorem choiceRound (f : EvalChoice) : toChoice (ofChoice f) = f := by
  funext p
  simp only [toChoice,ofChoice,decide_eq_true_eq]

theorem oracleRound (f : EvalOracle) : ofChoice (toChoice f) = f := by
  funext p
  simp only [toChoice,ofChoice,Bool.decide_eq_true]

theorem choiceInj {f g : EvalOracle} : toChoice f = toChoice g ↔ f = g :=
  ⟨fun h => (oracleRound f).symm.trans ((congrArg ofChoice h).trans (oracleRound g)),congrArg _⟩

theorem oracleSet (f : EvalChoice → EvalChoice) (s : State α) : getEvalOracle (setEvalOracle f s) = f (getEvalOracle s) :=
  choiceRound _

theorem ptrSet (f) (s : State α) : getPtrEq (setPtrEq f s) = f (getPtrEq s) := by
  funext i j
  simp only [getPtrEq,setPtrEq,decide_eq_true_eq]

theorem propsInj {A B : Type _} {f g : A → B → Bool} : ((fun a b => f a b = true) = fun a b => g a b = true) ↔ f = g :=
  ⟨fun h => funext fun a => funext fun b => Bool.eq_iff_iff.mpr (iff_of_eq (congrFun (congrFun h a) b)),fun h => h ▸ rfl⟩

theorem initSet (f) (s : EvalState) : getInitOK (setInitOK f s) = f (getInitOK s) := by
  funext i j
  simp only [getInitOK,setInitOK,decide_eq_true_eq]

theorem initialisedSet (f) (s : EvalState) : getInitialised (setInitialised f s) = f (getInitialised s) :=
  propext (@decide_eq_true_iff _ (Classical.propDecidable _))

theorem stateEq (s t : State α) : (s = t) = (s.clock = t.clock ∧ s.refs = t.refs ∧ s.ffi = t.ffi ∧
    s.nextType = t.nextType ∧ s.nextExn = t.nextExn ∧ s.evalState = t.evalState ∧ getPtrEq s = getPtrEq t ∧
    getEvalOracle s = getEvalOracle t) := by
  have ptr : getPtrEq s = getPtrEq t ↔ s.ptrEq = t.ptrEq := propsInj
  have oracle : getEvalOracle s = getEvalOracle t ↔ s.evalOracle = t.evalOracle := choiceInj
  rw [ptr,oracle]
  cases s
  cases t
  simp only [State.mk.injEq]
  exact propext ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨e,a,b,c,d,g,f,h⟩,fun ⟨e,a,b,c,d,g,f,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

theorem evalStateEq (s t : EvalState) : (s = t) = (s.decode = t.decode ∧ s.counter = t.counter ∧
    getInitOK s = getInitOK t ∧ getInitialised s = getInitialised t ∧ s.closure = t.closure ∧ s.history = t.history) := by
  have ok : getInitOK s = getInitOK t ↔ s.initOK = t.initOK := propsInj
  have init : getInitialised s = getInitialised t ↔ s.initialised = t.initialised := by
    simp only [getInitialised,eq_iff_iff,Bool.coe_iff_coe]
  rw [ok,init]
  cases s
  cases t
  simp only [EvalState.mk.injEq]

theorem decInduct {Q : Dec → Prop} (letD : ∀ l p e, Q (.letD l p e)) (letrecD : ∀ l fs, Q (.letrecD l fs))
    (typeD : ∀ l ts, Q (.typeD l ts)) (abbrevD : ∀ l xs k t, Q (.abbrevD l xs k t))
    (exnD : ∀ l k ts, Q (.exnD l k ts)) (modD : ∀ ds : List Dec, (∀ d ∈ ds, Q d) → ∀ m, Q (.modD m ds))
    (localD : ∀ a b : List Dec, (∀ d ∈ a, Q d) ∧ (∀ d ∈ b, Q d) → Q (.localD a b)) (envD : ∀ x, Q (.envD x))
    (openD : ∀ l path, Q (.openD l path)) : ∀ d, Q d :=
  Dec.rec (motive_2 := fun ds => ∀ d ∈ ds, Q d) letD letrecD typeD abbrevD exnD
    (fun m ds h => modD ds h m) (fun a b ha hb => localD a b ⟨ha,hb⟩) envD openD
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)

private def updates := "repeat' first | rfl | apply And.intro | exact ptrSet _ _ | exact oracleSet _ _" ++
  " | exact initSet _ _ | exact initialisedSet _ _ | intro"

private def proofs : List (String × String) := [
  ("bool_EXISTS_UNIQUE_DEF","rfl"),
  ("pred_set_INTER_DEF","exact fun s t => (setComp (inter s t)).symm"),
  ("pred_set_DISJOINT_DEF","exact fun s t => propext ⟨fun h => funext fun x => propext ⟨fun m => h x m.1 m.2,False.elim⟩,
    fun h x a b => cast (congrFun h x) ⟨a,b⟩⟩"),
  ("pred_set_SUBSET_DEF",compute),
  ("pred_set_DIFF_DEF","exact fun s t => (setComp (diff s t)).symm"),
  ("option_OPTION_ALL_def",compute),
  ("option_OPTION_MAP_DEF",compute),
  ("list_MAP2_DEF",compute),
  ("list_isPREFIX","exact ⟨fun _ => eq_true List.nil_prefix,prefixCases⟩"),
  ("indexedLists_MAPi_def","exact ⟨fun _ => rfl,fun _ _ _ => List.mapIdx_cons⟩"),
  ("finite_map_FLOOKUP_o_f","exact (lookupRange _ _ _).trans (mapOption _ _)"),
  ("llist_LCONS_11","exact fun _ _ _ _ => propext LazyList.consEq"),
  ("llist_LCONS_NOT_NIL","exact fun _ _ => ⟨LazyList.consNe,fun h => LazyList.consNe h.symm⟩"),
  ("llist_llist_CASES","exact LazyList.cases"),
  ("llist_llist_Axiom_1ue","exact LazyList.unfoldUnique"),
  ("llist_LTAKE_THM",compute),
  ("llist_toList_THM","exact ⟨LazyList.toListOf [],LazyList.toListCons⟩"),
  ("llist_fromList_def",compute),
  ("llist_LPREFIX_def","exact LazyList.beforeCases"),
  ("lprefix_lub_lprefix_lub_def",compute),
  ("dec_11","simp [All]"), ("dec_distinct","simp [All]"),
  ("dec_induction","exact fun _ ⟨a,b,c,d,e,f,g,h,i⟩ => decInduct a b c d e f g h i"),
  ("dec_nchotomy","intro d; cases d <;> simp"),
  ("dec_case_def",compute),
  ("source_eval_state_component_equality","exact evalStateEq"),
  ("source_eval_state_accfupds",updates),
  ("state_component_equality","exact stateEq"),
  ("state_accfupds",updates)]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  for x in [progLibrary,progSyntax,progStates] do Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Programs.Facts
