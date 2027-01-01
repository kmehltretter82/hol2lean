import Hol2Lean.Candle.Monadic.Session
import Hol2Lean.Candle.Monadic.Proof.Exact

/- A consumer of proof sessions. It defines a constant, uses it in a proof,
   extends the theory again and reuses the earlier theorem. A second trace
   admits an axiom and reports it. The oracle is arbitrary throughout. -/
namespace Hol2Lean.Candle.Monadic.Tests.Session
open Lean Monadic.Session
open Hol2Lean.Candle.Monadic.Proof Faithful Lib
open Synth (H_term H_type H_update h_init_ctxt h_equation h_typeof h_CLOSED h_tvars)

private def a := H_type.Tyvar (lit "A")
private def x := H_term.Var (lit "x") a
private def y := H_term.Var (lit "y") a
private def identity := H_term.Abs x x
private noncomputable abbrev arrow := h_mk_fun_ty a a
private noncomputable def f := H_term.Var (lit "f") arrow
private noncomputable def constant := H_term.Const (lit "id") arrow

private theorem ta {c} : h_TYPE c a := varOk _ _
private theorem okX {c} : h_TERM c x := ta
private theorem okY {c} : h_TERM c y := ta
private theorem okId {c} : h_TERM c identity := ⟨_,_,rfl,ta,ta⟩

private theorem closed : h_CLOSED identity := fun _ _ h => h.1 h.2
private theorem vars : ∀ v ∈ h_tvars identity, v ∈ Synth.h_tyvars (h_typeof identity) := by
  have one : Synth.h_tyvars a = [lit "A"] := Synth.Syntax.tyvars_def.1 _
  have all : h_tvars identity = [lit "A"] := by
    rw [identity, Synth.Syntax.tvars_def.2.2.2, show h_tvars x = [lit "A"] from one]
    simp [listUnion, listInsert]
  intro v m
  rw [all] at m
  rw [show h_typeof identity = .Tyapp (lit "fun") [a,a] from rfl, Synth.Syntax.tyvars_def.2]
  simp only [List.foldr, one]
  exact (memUnion v _ _).mpr (.inl m)

/- The first trace has five calls. newType returns no theorem, so the last
   call refers to theorems 1 and 2. -/

noncomputable def definition := defining (lit "id") identity
noncomputable def hypothesis := h_equation constant f

noncomputable def trace : List Call := [
  .define definition,          -- 0: ⊢ id = λx. x
  .sym 0,                      -- 1: ⊢ (λx. x) = id
  .assume hypothesis,          -- 2: id = f ⊢ id = f
  .newType (lit "box") 0,
  .trans 1 2]                  -- 3: id = f ⊢ (λx. x) = f

noncomputable def declared : H_update := .ConstSpec [(lit "id",identity)] definition
noncomputable def boxed : H_update := .NewType (lit "box") 0

noncomputable def results : List H_thm := [
  .Sequent [] (h_equation constant identity), .Sequent [] (h_equation identity constant),
  .Sequent [hypothesis] hypothesis, .Sequent [hypothesis] (h_equation identity f)]

theorem trace_run (o) : run (initial o) trace =
    (⟨results,recorded boxed (recorded declared (initial o).state)⟩,none) := by
  have hs := (initial_valid o).state
  obtain ⟨define,up,th⟩ := definitionRun (n := lit "id") hs okId closed vars
    (lookupNone.mpr (show lit "id" ∉ [lit "="] by decide))
  have hs₁ : h_STATE (declared::h_init_ctxt) (recorded declared (initial o).state) := recordedState hs up
  have std := standardSig hs₁.2.1
  have okC : h_TERM (declared::h_init_ctxt) constant := (theoremTerms _ _ _ th).2.1.2.1
  have okF : h_TERM (declared::h_init_ctxt) f := arrowOK std ta ta
  have okH : h_TERM (declared::h_init_ctxt) hypothesis := eqTerm std okC okF rfl
  have assumed : h_ASSUME hypothesis (recorded declared (initial o).state) =
      (.success (.Sequent [hypothesis] hypothesis),recorded declared (initial o).state) := by
    rw [assumeRun okH hs₁, cond, ite_eq_left (show h_typeof hypothesis = h_bool_ty from rfl)]; rfl
  have typed := newTypeRun (n := lit "box") hs₁ 0
    (lookupNone.mpr (show lit "box" ∉ [lit "bool",lit "fun"] by decide))
  have middle : h_aconv constant constant := (aconvEq okC okC).mpr (alphaRefl _)
  have chained (s) : h_TRANS (.Sequent [] (h_equation identity constant)) (.Sequent [hypothesis] hypothesis) s =
      (.success (.Sequent [hypothesis] (h_equation identity f)),s) := by
    rw [hypothesis, transOnEquations, cond, ite_eq_left middle, unionEq, leftNil]; rfl
  have okV : h_TERM h_init_ctxt (.Var (lit "id") arrow) := arrowOK (standardSig hs.2.1) ta ta
  have okD : h_TERM h_init_ctxt definition := eqTerm (standardSig hs.2.1) okV okId rfl
  let s₁ := recorded declared (initial o).state
  refine run_next (new := [.Sequent [] (h_equation constant identity)]) (t := s₁) ?_ (r := none) ?_
  · rw [Call.act, check_pass]
    · exact call_returns define
    · exact okD
  refine run_next (new := [.Sequent [] (h_equation identity constant)]) (t := s₁) ?_ (r := none) ?_
  · rw [Call.act, fetch_found rfl]
    exact call_returns (congrFun (symRun [] constant identity rfl) s₁)
  refine run_next (new := [.Sequent [hypothesis] hypothesis]) (t := s₁) ?_ (r := none) ?_
  · rw [Call.act, check_pass]
    · exact call_returns assumed
    · exact okH
  refine run_next (new := []) (t := recorded boxed s₁) ?_ (r := none) ?_
  · rw [Call.act]; exact call_returns typed.1
  refine run_next (new := [.Sequent [hypothesis] (h_equation identity f)]) (t := recorded boxed s₁) ?_
    (r := none) rfl
  rw [Call.act, fetch_found rfl, fetch_found rfl]
  exact call_returns (chained _)

/-- The final context and oracle. No axiom was assumed. -/
example (o) : let S := (run (initial o) trace).1
    S.context = boxed::declared::h_init_ctxt ∧ oracle S.state = o ∧ assumptions S.context = [] := by
  rw [trace_run]; exact ⟨rfl,rfl,rfl⟩

/-- The last theorem is derivable in the final theory. Only the general
    theorem about sessions is needed, not a check of each call. -/
theorem trace_sound : h_THM (boxed::declared::h_init_ctxt) (.Sequent [hypothesis] (h_equation identity f)) :=
  run_sound (initial_valid fun _ => False) (trace_run _) _
    (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

/- The second trace admits x = y as an axiom. -/

noncomputable def axiomatic : List Call := [.newAxiom (h_equation x y),.sym 0]

theorem axiomatic_run (o) : run (initial o) axiomatic =
    (⟨[.Sequent [] (h_equation x y),.Sequent [] (h_equation y x)],
      recorded (.NewAxiom (h_equation x y)) (initial o).state⟩,none) := by
  have hs := (initial_valid o).state
  have ok : h_TERM h_init_ctxt (h_equation x y) := eqTerm (standardSig hs.2.1) okX okY rfl
  refine run_next (new := [.Sequent [] (h_equation x y)])
    (t := recorded (.NewAxiom (h_equation x y)) (initial o).state) ?_ (r := none) ?_
  · rw [Call.act, check_pass]
    · exact call_returns (newAxiomRun hs ok rfl).1
    · exact ok
  refine run_next (new := [.Sequent [] (h_equation y x)])
    (t := recorded (.NewAxiom (h_equation x y)) (initial o).state) ?_ (r := none) rfl
  rw [Call.act, fetch_found rfl]
  exact call_returns (congrFun (symRun [] x y rfl) _)

/-- Both the calls and the final theory name the assumption. -/
example (o) : axiomsOf axiomatic = [h_equation x y] ∧
    assumptions (run (initial o) axiomatic).1.context = [h_equation x y] ∧ axiomsOf trace = [] := by
  rw [axiomatic_run]; exact ⟨rfl,rfl,rfl⟩

/- Failures name the call and keep the session before it. -/

private theorem reflexive (o) {t} (ht : h_TERM h_init_ctxt t) {l T r}
    (rest : run ⟨[.Sequent [] (h_equation t t)],(initial o).state⟩ l = (T,r)) :
    run (initial o) (.refl t::l) = (T,r.map fun (n,e) => (n + 1,e)) := by
  refine run_next (new := [.Sequent [] (h_equation t t)]) (t := (initial o).state) ?_ rest
  rw [Call.act, check_pass]
  · exact call_returns (reflResult ht (initial_valid o).state).1
  · exact ht

/-- Theorem 7 does not exist. -/
example (o) : run (initial o) [.refl x,.sym 7] =
    (⟨[.Sequent [] (h_equation x x)],(initial o).state⟩,some (1,.unknown 7)) := by
  refine reflexive o okX (r := some (0,.unknown 7)) (run_fails ?_)
  rw [Call.act]; exact fetch_missing rfl

/-- The constant id cannot be used before its definition. -/
example (o) : run (initial o) [.refl x,.refl constant,.define definition] =
    (⟨[.Sequent [] (h_equation x x)],(initial o).state⟩,some (1,.invalid)) := by
  refine reflexive o okX (r := some (0,.invalid)) (run_fails ?_)
  rw [Call.act, check_stop]
  intro h
  obtain ⟨b,e,_⟩ := (Synth.Syntax.term_ok_def.2.1 _ _ _).mp h
  have m := lookupMember ((lookupFirst _ _ _).mpr ((flookup_eq _ _ _).mp e))
  exact absurd (List.mem_map.mpr ⟨_,m,rfl⟩ : lit "id" ∈ (tms h_init_ctxt).map Prod.fst)
    (show lit "id" ∉ [lit "="] by decide)

/-- The kernel rejects a second bool. The last call never runs. -/
example (o) : ∃ e, run (initial o) [.refl x,.newType (lit "bool") 1,.refl y] =
    (⟨[.Sequent [] (h_equation x x)],(initial o).state⟩,some (1,.raised e)) := by
  obtain ⟨e,taken⟩ := newTypeTaken (s := (initial o).state) (n := lit "bool") (a := 0) 1 (ite_eq_left rfl)
  refine ⟨e,reflexive o okX (r := some (0,.raised e)) (run_fails ?_)⟩
  rw [Call.act]; exact call_raises taken

/- No call accepts a sequent, so callers can only refer to theorems that the
   kernel returned. The general theorems use the standard axioms. -/
run_cmd do
  let .inductInfo i ← getConstInfo ``Call | throwError "expected an inductive type"
  unless i.ctors.length == 19 do throwError "expected 13 rules and 6 updates"
  for n in i.ctors do
    if (← getConstInfo n).type.getUsedConstants.contains ``H_thm then throwError "{n} accepts a theorem"
  for n in [``run_valid, ``run_sound, ``run_keeps, ``run_stops, ``trace_run, ``trace_sound, ``axiomatic_run] do
    discard <| Statements.checkedAxioms n

end Hol2Lean.Candle.Monadic.Tests.Session
