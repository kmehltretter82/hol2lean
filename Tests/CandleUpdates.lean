import Hol2Lean.Candle.Monadic.Proof.Exact
import Hol2Lean.Candle.Monadic.Proof

/- Run instantiation and the six theory updates on inputs they accept and on
   inputs they must reject. The oracle is arbitrary throughout. -/
namespace Hol2Lean.Candle.Monadic.Tests.Updates
open Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_init_ctxt h_equation h_typeof h_VFREE_IN h_VSUBST h_INST_CORE
  h_TYPE_SUBST h_TERM_IMAGE h_CLOSED h_tvars)

private def a := H_type.Tyvar (lit "A")
private def b := H_type.Tyvar (lit "B")
private def x := H_term.Var (lit "x") a
private def y := H_term.Var (lit "y") a
private def xb := H_term.Var (lit "x") b

private noncomputable def state (o : Nat → Prop) : H_hol_refs :=
  .hol_refs (tys h_init_ctxt) (tms h_init_ctxt) [] h_init_ctxt o

private theorem valid (o) : h_STATE h_init_ctxt (state o) := ⟨rfl,.refl,rfl,rfl,rfl⟩
private abbrev OK := h_TERM h_init_ctxt
private theorem ta : h_TYPE h_init_ctxt a := varOk _ _
private theorem tb : h_TYPE h_init_ctxt b := varOk _ _
private theorem okX : OK x := ta
private theorem okY : OK y := ta
private theorem okXb : OK xb := tb
private theorem apart : ¬a = b := fun h => (show lit "A" ≠ lit "B" from by decide) (H_type.Tyvar.inj h)
private theorem differ : x ≠ y :=
  fun h => (show lit "x" ≠ lit "y" from by decide) (H_term.Var.inj h).1

private theorem selfEq {u} (hu : OK u) : h_THM h_init_ctxt (.Sequent [] (h_equation u u)) :=
  Synth.Syntax.proves_REFL u (theoryOf h_init_ctxt) ⟨initial,hu⟩

/- INST avoids capture. Replacing x by y in λy. x must rename the binder. -/

private theorem capture : ∃ m, H_term.Var m a ≠ y ∧ h_VSUBST [(y,x)] (.Abs y x) = .Abs (.Var m a) y := by
  have drop : dropVar y [(y,x)] = [(y,x)] := by simp [dropVar, filter, uncurry, differ]
  have sub : h_VSUBST [(y,x)] x = y := ite_eq_left rfl
  rcases underAbs [(y,x)] (lit "y") a x with ⟨safe,_⟩ | ⟨m,⟨_,_,fresh⟩,e⟩
  · exact absurd ⟨(y,x),by rw [show H_term.Var (lit "y") a = y from rfl, drop]; exact List.mem_cons_self,rfl,rfl⟩ safe
  · rw [show H_term.Var (lit "y") a = y from rfl, drop] at fresh e
    rw [sub] at fresh
    refine ⟨m,fun h => fresh (show y = H_term.Var m a from h.symm),e.trans ?_⟩
    have away : ¬y = x := fun h => differ h.symm
    have both : h_VSUBST ((.Var m a,y)::[(y,x)]) x = y := (ite_eq_right away).trans (ite_eq_left rfl)
    rw [both]

private theorem shadow : h_VSUBST [(y,x)] (.Abs x x) = .Abs x x := by
  have drop : dropVar x [(y,x)] = [] := by simp [dropVar, filter, uncurry]
  rcases underAbs [(y,x)] (lit "x") a x with ⟨_,e⟩ | ⟨m,⟨⟨p,k,_⟩,_⟩,_⟩
  · rw [show H_term.Var (lit "x") a = x from rfl, drop] at e
    exact e
  · rw [show H_term.Var (lit "x") a = x from rfl, drop] at k
    exact nomatch k

private theorem okK : OK (.Abs y x) := ⟨_,_,rfl,ta,ta⟩
private theorem okI : OK (.Abs x x) := ⟨_,_,rfl,ta,ta⟩
private theorem terms : Terms h_init_ctxt [(y,x)] := fun p m => by
  obtain rfl := List.mem_singleton.mp m; exact ⟨okY,okX⟩
private theorem typed : ∀ p ∈ [(y,x)], ∃ n, p.2 = H_term.Var n (h_typeof p.1) := fun p m => by
  obtain rfl := List.mem_singleton.mp m; exact ⟨_,rfl⟩

private theorem substEq (i : Env) {u v} (e : h_VSUBST i u = v) (t : h_typeof u = h_typeof v) :
    h_VSUBST i (h_equation u u) = h_equation v v := by
  have split : h_VSUBST i (h_equation u u) =
    .Comb (.Comb (equals (h_typeof u)) (h_VSUBST i u)) (h_VSUBST i u) := rfl
  rw [split, e, t]; rfl

private theorem noHyps {f} : h_TERM_IMAGE f [] = [] := by rw [h_TERM_IMAGE]

/-- From ⊢ (λy. x) = (λy. x) we get ⊢ (λz. y) = (λz. y) with z ≠ y. -/
example (o) : ∃ m, H_term.Var m a ≠ y ∧
    h_INST [(y,x)] (.Sequent [] (h_equation (.Abs y x) (.Abs y x))) (state o) =
      (.success (.Sequent [] (h_equation (.Abs (.Var m a) y) (.Abs (.Var m a) y))),state o) := by
  obtain ⟨m,ne,e⟩ := capture
  refine ⟨m,ne,(instExact terms typed (selfEq okK) (valid o)).trans ?_⟩
  rw [substEq _ e rfl, noHyps]

/-- A bound x is not replaced. -/
example (o) : h_INST [(y,x)] (.Sequent [] (h_equation (.Abs x x) (.Abs x x))) (state o) =
    (.success (.Sequent [] (h_equation (.Abs x x) (.Abs x x))),state o) := by
  refine (instExact terms typed (selfEq okI) (valid o)).trans ?_
  rw [substEq _ shadow rfl, noHyps]

/-- INST rejects a replacement whose type differs from the variable's. -/
example (o) : ∃ e, h_INST [(xb,y)] (.Sequent [] (h_equation y y)) (state o) = (.failure e,state o) := by
  obtain ⟨e,run⟩ := substRejected (t := h_equation y y) (n := lit "y") (a := a) okXb (valid o)
    fun h => apart h.symm
  refine ⟨e,?_⟩
  rw [Monadic.Facts.INST_def]
  simp only [letIn]
  rw [bindSuccess (op := h_term_image _ _) (a := []) (by rw [h_term_image]; rfl)]
  exact bindFailure run _

/- INST_TYPE retries after a clash. In λ(x:B). (x:A) the two variables differ
   only in type. Replacing A by B makes them equal, so the binder is renamed. -/

private def i : TySubst := [(b,a)]
private theorem subA : h_TYPE_SUBST i a = b := by
  rw [a, Synth.Syntax.TYPE_SUBST_def.1]; exact ite_eq_left rfl
private theorem subB : h_TYPE_SUBST i b = b := by
  rw [b, Synth.Syntax.TYPE_SUBST_def.1]; exact ite_eq_right apart
private theorem xs : xb ≠ x := fun h => apart (H_term.Var.inj h).2.symm

private theorem coreX (e : Env) (v) (h : revAssocd xb e x = v) : h_INST_CORE e i x =
    cond (v = x) (.result xb) (.clash xb) := by
  have k := Synth.Syntax.INST_CORE_def.1 (lit "x") i a e
  simp only [letIn, subA] at k
  exact h ▸ k

private theorem renames : ∃ m, H_term.Var m b ≠ xb ∧
    h_INST_CORE [] i (.Abs xb x) = .result (.Abs (.Var m b) xb) := by
  obtain ⟨m,hm⟩ : ∃ m, Synth.h_VARIANT xb (lit "x").bytes b = m := ⟨_,rfl⟩
  have ne : H_term.Var m b ≠ xb := fun h =>
    (Synth.firstFresh xb (lit "x").bytes b).1 (by rw [← hm] at h; exact h.symm)
  refine ⟨m,ne,?_⟩
  have plain : h_INST_CORE [] i x = .result xb := (coreX [] x rfl).trans (pick rfl)
  have stop : h_INST_CORE [(xb,xb)] i x = .clash xb :=
    (coreX [(xb,xb)] xb (ite_eq_left rfl)).trans (skip xs)
  have again : h_INST_CORE [(.Var m b,.Var m b)] i x = .result xb :=
    (coreX [(.Var m b,.Var m b)] x (ite_eq_right ne)).trans (pick rfl)
  have same : h_VSUBST [(.Var m b,xb)] x = x := ite_eq_right xs
  rw [Synth.Syntax.INST_CORE_def.2.2.2]
  simp only [letIn, show Synth.h_dest_var xb = (lit "x",b) from rfl, uncurry, subB,
    show H_term.Var (lit "x") b = xb from rfl, stop, plain]
  rw [skip (p := isResult (Result.clash xb)) id,
    skip (p := ¬clashed (Result.clash xb) = xb) (not_not_intro rfl)]
  rw [show (Result.result xb).value = xb from rfl, hm, same, again]
  rw [pick (p := isResult (Result.result xb)) trivial]
  rfl

private theorem coreComb {e j f y g z} (hf : h_INST_CORE e j f = .result g)
    (hy : h_INST_CORE e j y = .result z) : h_INST_CORE e j (.Comb f y) = .result (.Comb g z) := by
  rw [Synth.Syntax.INST_CORE_def.2.2.1]
  simp only [letIn, hf, hy]
  rw [skip (p := isClash (Result.result g)) id, skip (p := isClash (Result.result z)) id]
  rfl

private theorem substFun (j c d) : h_TYPE_SUBST j (h_mk_fun_ty c d) =
    h_mk_fun_ty (h_TYPE_SUBST j c) (h_TYPE_SUBST j d) := Synth.Syntax.TYPE_SUBST_def.2 _ _ _
private theorem substBool (j) : h_TYPE_SUBST j h_bool_ty = h_bool_ty := Synth.Syntax.TYPE_SUBST_def.2 _ _ _

/-- From ⊢ (λ(x:B). (x:A)) = (λ(x:B). (x:A)) we get ⊢ (λz. x) = (λz. x) at
    type B, where z differs from x. -/
example (o) : ∃ m, H_term.Var m b ≠ xb ∧
    h_INST_TYPE i (.Sequent [] (h_equation (.Abs xb x) (.Abs xb x))) (state o) =
      (.success (.Sequent [] (h_equation (.Abs (.Var m b) xb) (.Abs (.Var m b) xb))),state o) := by
  obtain ⟨m,ne,core⟩ := renames
  have good : Types h_init_ctxt i := fun p m => by obtain rfl := List.mem_singleton.mp m; exact ⟨tb,ta⟩
  have okT : OK (.Abs xb x) := ⟨_,_,rfl,tb,ta⟩
  refine ⟨m,ne,(instTypeRun good (selfEq okT) (valid o)).trans ?_⟩
  have ty : h_TYPE_SUBST i (h_mk_fun_ty (h_mk_fun_ty b a) (h_mk_fun_ty (h_mk_fun_ty b a) h_bool_ty)) =
      h_mk_fun_ty (h_mk_fun_ty b b) (h_mk_fun_ty (h_mk_fun_ty b b) h_bool_ty) := by
    simp only [substFun, substBool, subA, subB]
  have const : h_INST_CORE [] i (equals (h_mk_fun_ty b a)) = .result (equals (h_mk_fun_ty b b)) := by
    rw [equals, Synth.Syntax.INST_CORE_def.2.1]
    exact congrArg (fun t => Result.result (H_term.Const (lit "=") t)) ty
  have all : Synth.h_INST i (h_equation (.Abs xb x) (.Abs xb x)) =
      h_equation (.Abs (.Var m b) xb) (.Abs (.Var m b) xb) :=
    congrArg Result.value (coreComb (coreComb const core) core)
  rw [all, noHyps]

/- Theory updates. -/

private theorem newTypeName : lookup (h_the_type_constants (state o)) (lit "box") = none :=
  lookupNone.mpr (by change lit "box" ∉ [lit "bool",lit "fun"]; decide)
private theorem newName {o n} (h : n ∉ [lit "="]) : lookup (h_the_term_constants (state o)) n = none :=
  lookupNone.mpr h

example (o) : h_new_type (lit "box",1) (state o) = (.success (),recorded (.NewType (lit "box") 1) (state o)) :=
  (newTypeRun (valid o) 1 newTypeName).1
example (o) : ∃ e, h_new_type (lit "bool",1) (state o) = (.failure e,state o) :=
  newTypeTaken (a := 0) 1 (ite_eq_left rfl)

example (o) : h_new_constant (lit "c",a) (state o) =
    (.success (),recorded (.NewConst (lit "c") a) (state o)) :=
  (newConstantRun (valid o) ta (newName (by decide))).1
example (o) : ∃ e, h_new_constant (lit "=",a) (state o) = (.failure e,state o) :=
  newConstantTaken (ite_eq_left rfl)

/-- new_axiom accepts any proposition, here x = y. It rejects x itself. -/
example (o) : h_new_axiom (h_equation x y) (state o) = (.success (.Sequent [] (h_equation x y)),
      recorded (.NewAxiom (h_equation x y)) (state o)) ∧
    h_the_axioms (recorded (.NewAxiom (h_equation x y)) (state o)) = [.Sequent [] (h_equation x y)] :=
  ⟨(newAxiomRun (valid o) (eqTerm initStd okX okY rfl) rfl).1,rfl⟩
example (o) : ∃ e, h_new_axiom x (state o) = (.failure e,state o) := by
  rw [Monadic.Facts.new_axiom_def, bindSuccess (typeRun okX (valid o)),
    skip (p := h_type_eq (h_typeof x) h_bool_ty) fun h =>
      absurd ((typeEq _ _).mp h) (show a ≠ h_bool_ty from fun k => nomatch k)]
  exact ⟨_,rfl⟩

/- Definitions. id := λx. x is closed and its type mentions A. -/

private theorem closedId : h_CLOSED (.Abs x x) := fun _ _ h => h.1 h.2
private theorem tyvarsA : Synth.h_tyvars a = [lit "A"] := Synth.Syntax.tyvars_def.1 _
private theorem varsX : h_tvars x = [lit "A"] := tyvarsA
private theorem union1 {v : MLString} : listUnion [v] [v] = [v] := by simp [listUnion, listInsert]
private theorem varsI : h_tvars (.Abs x x) = [lit "A"] := by
  rw [Synth.Syntax.tvars_def.2.2.2, varsX, union1]
private theorem varsId : ∀ v ∈ h_tvars (.Abs x x), v ∈ Synth.h_tyvars (h_typeof (.Abs x x)) := by
  intro v m
  rw [varsI] at m
  rw [show h_typeof (.Abs x x) = .Tyapp (lit "fun") [a,a] from rfl, Synth.Syntax.tyvars_def.2]
  simp only [List.foldr, tyvarsA]
  exact (memUnion v _ _).mpr (.inl m)

example (o) : h_new_basic_definition (defining (lit "id") (.Abs x x)) (state o) =
    (.success (.Sequent [] (h_equation (.Const (lit "id") (h_mk_fun_ty a a)) (.Abs x x))),
      recorded (.ConstSpec [(lit "id",.Abs x x)] (defining (lit "id") (.Abs x x))) (state o)) :=
  (definitionRun (valid o) okI closedId varsId (newName (by decide))).1

/-- A taken name. -/
example (o) : ∃ e, h_new_basic_definition (defining (lit "=") (.Abs x x)) (state o) = (.failure e,state o) :=
  definitionTaken (valid o) okI (ite_eq_left rfl)

/-- A witness with a free variable. -/
example (o) : ∃ e, h_new_basic_definition (defining (lit "c") x) (state o) = (.failure e,state o) :=
  definitionRejected (valid o) okX fun h => h.1 (lit "x") a rfl

/-- A witness whose type hides a type variable. The constant would have to
    denote a statement about A while its own type is bool. -/
example (o) : ∃ e, h_new_basic_definition (defining (lit "c") (h_equation (.Abs x x) (.Abs x x))) (state o) =
    (.failure e,state o) :=
  definitionRejected (valid o) (eqTerm initStd okI okI rfl) fun h => by
    have m := h.2 (lit "A") (by
      rw [h_equation, Synth.Syntax.tvars_def.2.2.1]
      exact (memUnion _ _ _).mpr (.inr (varsI ▸ List.mem_cons_self)))
    rw [show h_typeof (h_equation (.Abs x x) (.Abs x x)) = .Tyapp (lit "bool") [] from rfl,
      Synth.Syntax.tyvars_def.2] at m
    exact nomatch m

/- A type of all x with x = x. The kernel returns both inverse laws. -/

private noncomputable def P := H_term.Abs x (h_equation x x)
private theorem okP : OK P := ⟨_,_,rfl,ta,eqTerm initStd okX okX rfl⟩
private theorem closedP : h_CLOSED P := fun _ _ h => h.2.elim (fun k => k.elim (nomatch ·) fun k => h.1 k) fun k => h.1 k

private theorem inhabited : h_THM h_init_ctxt (.Sequent [] (.Comb P x)) := by
  have beta := Synth.Syntax.proves_BETA (h_equation x x) (theoryOf h_init_ctxt) a (lit "x")
    ⟨initial,ta,eqTerm initStd okX okX rfl⟩
  have h := Synth.Syntax.proves_EQ_MP [] [] _ _ _ _ ⟨symmetry beta,selfEq okX,alphaRefl _⟩
  rw [leftNil] at h
  exact h

private noncomputable abbrev box := H_type.Tyapp (lit "box") [a]

private theorem boxed : wrapped (lit "box") P = box := by
  have bools : Synth.h_tyvars h_bool_ty = [] := Synth.Syntax.tyvars_def.2 _ _
  have funs (c d) : Synth.h_tyvars (h_mk_fun_ty c d) =
      listUnion (Synth.h_tyvars c) (listUnion (Synth.h_tyvars d) []) := Synth.Syntax.tyvars_def.2 _ _
  have arrows : Synth.h_tyvars (h_mk_fun_ty a (h_mk_fun_ty a h_bool_ty)) = [lit "A"] := by
    rw [funs, funs, bools, tyvarsA]
    simp [listUnion, listInsert]
  have eq : h_tvars (equals a) = [lit "A"] := arrows
  have vars : h_tvars P = [lit "A"] := by
    rw [P, Synth.Syntax.tvars_def.2.2.2, varsX]
    change listUnion _ (h_tvars (.Comb (.Comb (equals a) x) x)) = _
    rw [Synth.Syntax.tvars_def.2.2.1, Synth.Syntax.tvars_def.2.2.1, eq, varsX, union1, union1, union1]
  rw [wrapped, parameters, vars]
  rfl

theorem boxRun (o) : h_new_basic_type_definition (lit "box",lit "mk",lit "dest",.Sequent [] (.Comb P x)) (state o) =
    (.success
      (.Sequent [] (h_equation (.Comb (.Const (lit "mk") (h_mk_fun_ty a box))
        (.Comb (.Const (lit "dest") (h_mk_fun_ty box a)) (.Var (lit "a") box))) (.Var (lit "a") box)),
       .Sequent [] (h_equation (.Comb P (.Var (lit "r") a))
        (h_equation (.Comb (.Const (lit "dest") (h_mk_fun_ty box a))
          (.Comb (.Const (lit "mk") (h_mk_fun_ty a box)) (.Var (lit "r") a))) (.Var (lit "r") a)))),
      recorded (.TypeDefn (lit "box") P (lit "mk") (lit "dest")) (state o)) := by
  have h := (typeDefinitionRun inhabited (valid o) closedP newTypeName (newName (n := lit "mk") (by decide))
    (newName (n := lit "dest") (by decide)) (by decide)).1
  rw [absLaw, repLaw, boxed] at h
  exact h

/-- The new operator and both constants are declared. -/
example (o) : h_the_type_constants (recorded (.TypeDefn (lit "box") P (lit "mk") (lit "dest")) (state o)) =
      [(lit "box",1),(lit "bool",0),(lit "fun",2)] ∧
    (h_the_term_constants (recorded (.TypeDefn (lit "box") P (lit "mk") (lit "dest")) (state o))).map Prod.fst =
      [lit "mk",lit "dest",lit "="] := by
  have one : (h_tvars P).length = 1 := by
    have h : (parameters P).map H_type.Tyvar = [a] := (H_type.Tyapp.inj boxed).2
    rw [← arity P, ← List.length_map H_type.Tyvar, h]; rfl
  refine ⟨?_,rfl⟩
  change (lit "box",(h_tvars P).length)::tys h_init_ctxt = _
  rw [one]; rfl

/-- A taken type name, a taken constant, and one name for both constants. -/
private theorem someNot {l : List (MLString × α)} {n c} (h : lookup l n = some c) : lookup l n ≠ none :=
  fun k => nomatch h.symm.trans k
example (o t) : ∃ e, h_new_basic_type_definition (lit "fun",lit "mk",lit "dest",t) (state o) = (.failure e,state o) :=
  typeDefinitionRejected (.inl (someNot (c := 2) ((ite_eq_right (by decide)).trans (ite_eq_left rfl))))
example (o t) : ∃ e, h_new_basic_type_definition (lit "box",lit "=",lit "dest",t) (state o) = (.failure e,state o) :=
  typeDefinitionRejected (.inr (.inl (someNot (ite_eq_left rfl))))
example (o t) : ∃ e, h_new_basic_type_definition (lit "box",lit "mk",lit "mk",t) (state o) = (.failure e,state o) :=
  typeDefinitionRejected (.inr (.inr (.inr rfl)))

end Hol2Lean.Candle.Monadic.Tests.Updates
