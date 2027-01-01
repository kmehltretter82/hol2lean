import Hol2Lean.Candle.Monadic.Proof

/- Run each equational rule on an input it accepts and on one it must
   reject. The contracts alone would also hold for a kernel that always
   fails. The state has an arbitrary oracle throughout. -/
namespace Hol2Lean.Candle.Monadic.Tests.Rules
open Hol2Lean.Candle.Monadic.Proof
open Lib
open Synth (H_term H_type h_init_ctxt h_equation h_typeof h_TERM_REMOVE h_ACONV h_ORDA)

section Runs
variable {s : H_hol_refs}

private abbrev raise (m : String) : Exc H_thm H_hol_exn := .failure (.Failure (lit m))

theorem eqMp (l r x y p) : h_EQ_MP (.Sequent l (h_equation x y)) (.Sequent r p) =
    cond (h_aconv x p) (stExReturn (.Sequent (h_term_union l r) y))
      (h_raise_Failure (lit "EQ_MP")) := by
  change cond ((61 : UInt8) = 61) (cond (h_aconv x p) _ _) _ = _
  rw [cond, ite_eq_left rfl]
  rfl

theorem abs (n a l x y) : h_ABS (.Var n a) (.Sequent l (h_equation x y)) =
    cond (existsIn (h_vfree_in (.Var n a)) l)
      (h_raise_Failure (lit "ABS: variable is free in assumptions"))
      (stExBind (h_safe_mk_eq (.Abs (.Var n a) x) (.Abs (.Var n a) y)) fun e =>
        stExReturn (.Sequent l e)) := by
  change cond ((61 : UInt8) = 61) (cond (existsIn (h_vfree_in (.Var n a)) l) _ _) _ = _
  rw [cond, ite_eq_left rfl]
  rfl

theorem beta (v b x) : h_BETA (.Comb (.Abs v b) x) =
    cond (x = v) (stExBind (h_safe_mk_eq (.Comb (.Abs v b) x) b) fun e =>
        stExReturn (.Sequent [] e))
      (h_raise_Failure (lit "BETA: not a trivial beta-redex")) := by
  rw [← termEq]
  rfl

/-- Both equations match and g has a function type. -/
theorem comb (l r f g x y) {b d} (run : h_type_of g s = (.success (h_mk_fun_ty b d),s)) :
    h_MK_COMB (.Sequent l (h_equation f g),.Sequent r (h_equation x y)) s =
      stExBind (h_type_of y) (fun t => cond (h_type_eq t b)
        (stExBind (h_safe_mk_eq (.Comb f x) (.Comb g y)) fun e =>
          stExReturn (.Sequent (h_term_union l r) e))
        (h_raise_Failure (lit "MK_COMB: types do not agree"))) s := by
  rw [Monadic.Facts.MK_COMB_def, h_equation, h_equation]
  simp only [pairCase, Synth.h_term_CASE, nameCase, letIn, matchName]
  change (cond (lit "=" = lit "=") (cond (lit "=" = lit "=") _ _) _ : Op) s = _
  rw [cond, ite_eq_left rfl, cond, ite_eq_left rfl, bindSuccess run]
  change (cond ((102 : UInt8) = 102) (cond ((117 : UInt8) = 117)
    (cond ((110 : UInt8) = 110) _ _) _) _ : Op) s = _
  rw [cond, ite_eq_left rfl, cond, ite_eq_left rfl, cond, ite_eq_left rfl]
  rfl

/-- Both equations match and the type of g is a variable. -/
theorem combStop (l r f g x y) {n} (run : h_type_of g s = (.success (.Tyvar n),s)) :
    h_MK_COMB (.Sequent l (h_equation f g),.Sequent r (h_equation x y)) s =
      (raise "MK_COMB: types do not agree",s) := by
  rw [Monadic.Facts.MK_COMB_def, h_equation, h_equation]
  simp only [pairCase, Synth.h_term_CASE, nameCase, letIn, matchName]
  change (cond (lit "=" = lit "=") (cond (lit "=" = lit "=") _ _) _ : Op) s = _
  rw [cond, ite_eq_left rfl, cond, ite_eq_left rfl, bindSuccess run]
  rfl

end Runs

private def a := H_type.Tyvar (lit "A")
private def x := H_term.Var (lit "x") a
private def y := H_term.Var (lit "y") a
private def idX := H_term.Abs x x
private def idY := H_term.Abs y y
private noncomputable def f := H_term.Var (lit "f") (h_mk_fun_ty a a)
private noncomputable def g := H_term.Var (lit "g") (h_mk_fun_ty a a)

private noncomputable def state (o : Nat → Prop) : H_hol_refs :=
  .hol_refs (tys h_init_ctxt) (tms h_init_ctxt) [] h_init_ctxt o

private theorem valid (o) : h_STATE h_init_ctxt (state o) := ⟨rfl,.refl,rfl,rfl,rfl⟩

private abbrev OK := h_TERM h_init_ctxt
private theorem ta : h_TYPE h_init_ctxt a := varOk _ _
private theorem okX : OK x := ta
private theorem okY : OK y := ta
private theorem okF : OK f := arrowOK initStd ta ta
private theorem okG : OK g := arrowOK initStd ta ta
private theorem okIdX : OK idX := ⟨_,_,rfl,ta,ta⟩
private theorem okIdY : OK idY := ⟨_,_,rfl,ta,ta⟩

private theorem same : h_ACONV idX idY :=
  Synth.Syntax.RACONV_rules.2.2.2 [] x y x y
    ⟨rfl,Synth.Syntax.RACONV_rules.1 _ _ _ _ _ (.inl rfl)⟩

private theorem differ : x ≠ y :=
  fun h => (show lit "x" ≠ lit "y" from by decide) (H_term.Var.inj h).1

/-- Assume an equation between two valid terms of the same type. -/
private theorem assumed {u v} (hu : OK u) (hv : OK v) (e : h_typeof u = h_typeof v) :
    h_THM h_init_ctxt (.Sequent [h_equation u v] (h_equation u v)) :=
  let ok := eqTerm initStd hu hv e
  Synth.Syntax.proves_ASSUME _ (theoryOf h_init_ctxt) ⟨initial,(typing initStd _ ok).1,ok⟩

private theorem selfEq {u} (hu : OK u) : h_THM h_init_ctxt (.Sequent [] (h_equation u u)) :=
  Synth.Syntax.proves_REFL u (theoryOf h_init_ctxt) ⟨initial,hu⟩

/- MK_COMB joins both hypothesis lists. It rejects an operator whose type is
   not a function type, although both inputs are valid equations. -/
private theorem combRun (o) : h_MK_COMB (.Sequent [h_equation f g] (h_equation f g),
      .Sequent [h_equation x y] (h_equation x y)) (state o) =
    (.success (.Sequent (h_term_union [h_equation f g] [h_equation x y])
      (h_equation (.Comb f x) (.Comb g y))),state o) := by
  have arrow : h_type_of g (state o) = (.success (h_mk_fun_ty a a),state o) := typeRun okG (valid o)
  have arg : h_type_of y (state o) = (.success a,state o) := typeRun okY (valid o)
  have ok : OK (.Comb f x) := combTerm initStd okF okX rfl
  rw [comb _ _ f g x y arrow, bindSuccess arg, cond, ite_eq_left ((typeEq a a).mpr rfl), bindSuccess (safeRun ok (valid o) _)]
  rfl

example (o : Nat → Prop) : h_THM h_init_ctxt
    (.Sequent (h_term_union [h_equation f g] [h_equation x y])
      (h_equation (.Comb f x) (.Comb g y))) :=
  (Facts.MK_COMB_thm _ _ _ _ _ _ ⟨assumed okF okG rfl,assumed okX okY rfl,valid o,combRun o⟩).2 _ rfl

example (o) : h_MK_COMB (.Sequent [] (h_equation x x),.Sequent [] (h_equation y y)) (state o) =
    (raise "MK_COMB: types do not agree",state o) :=
  combStop [] [] x x y y (typeRun okX (valid o))

/- ABS binds x in ⊢ x = x. It rejects x in [x = y] ⊢ x = y. -/
private theorem absRun (o) : h_ABS x (.Sequent [] (h_equation x x)) (state o) =
    (.success (.Sequent [] (h_equation idX idX)),state o) := by
  rw [x, abs, cond, ite_eq_right (fun h => h.elim fun _ k => nomatch k.1)]
  exact bindSuccess (safeRun okIdX (valid o) idX) _

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [] (h_equation idX idX)) :=
  (Facts.ABS_thm _ _ _ _ _ _ ⟨absRun o,okX,selfEq okX,valid o⟩).2 _ rfl

example (o) : h_ABS x (.Sequent [h_equation x y] (h_equation x y)) (state o) =
    (raise "ABS: variable is free in assumptions",state o) := by
  have free : h_vfree_in x (h_equation x y) := (freeInAll _ _).mpr (.inl (.inr rfl))
  rw [x] at free ⊢
  rw [abs, cond, ite_eq_left ⟨_,List.mem_cons_self,free⟩]
  rfl

/- BETA only contracts a redex applied to its own bound variable. -/
private theorem betaRun (o) : h_BETA (.Comb idX x) (state o) =
    (.success (.Sequent [] (h_equation (.Comb idX x) x)),state o) := by
  rw [idX, beta, cond, ite_eq_left rfl]
  exact bindSuccess (safeRun (combTerm initStd okIdX okX rfl) (valid o) x) _

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [] (h_equation (.Comb idX x) x)) :=
  (Facts.BETA_thm _ _ _ _ _ ⟨betaRun o,combTerm initStd okIdX okX rfl,valid o⟩).2 _ rfl

example (o) : h_BETA (.Comb idX y) (state o) =
    (raise "BETA: not a trivial beta-redex",state o) := by
  rw [idX, beta, cond, ite_eq_right differ.symm]
  rfl

/- p and q are alpha-equivalent and syntactically different. -/
private noncomputable def p := h_equation idX idX
private noncomputable def q := h_equation idY idY

private theorem okP : OK p := eqTerm initStd okIdX okIdX rfl
private theorem okQ : OK q := eqTerm initStd okIdY okIdY rfl
private theorem alike : h_aconv p q :=
  (aconvEq okP okQ).mpr (alphaComb (alphaComb (alphaRefl (equals (h_mk_fun_ty a a))) same) same)

/- EQ_MP accepts q for p and returns the right side of the equation. -/
private theorem eqMpRun (o) : h_EQ_MP (.Sequent [] (h_equation p p)) (.Sequent [] q) (state o) =
    (.success (.Sequent [] p),state o) := by
  rw [eqMp, cond, ite_eq_left alike, unionEq, leftNil]
  rfl

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [] p) :=
  (Facts.EQ_MP_thm _ _ _ _ _ _ ⟨selfEq okP,selfEq okIdY,valid o,eqMpRun o⟩).2 _ rfl

example (o) : h_EQ_MP (.Sequent [] (h_equation x y)) (.Sequent [] y) (state o) =
    (raise "EQ_MP",state o) := by
  have no : ¬ h_aconv x y := by
    rw [aconvEq okX okY, ← cmpEq, cmp, x, y, h_ORDA, Synth.h_ORDAV, termRead]
    decide
  rw [eqMp, cond, ite_eq_right no]
  rfl

/- DEDUCT_ANTISYM_RULE discharges an assumption made by both inputs, even if
   they name its bound variables differently. -/
private theorem deductRun (o) :
    h_DEDUCT_ANTISYM_RULE (.Sequent [p] p) (.Sequent [q] q) (state o) =
      (.success (.Sequent [] (h_equation p q)),state o) := by
  have drop {u v} (h : cmp u v = .eq) : h_TERM_REMOVE u [v] = [] := by
    rw [h_TERM_REMOVE]
    simp [letIn, cond, show h_ORDA [] u v = .eq from h]
  have eq := (cmpEq p q).mpr ((aconvEq okP okQ).mp alike)
  rw [Monadic.Facts.DEDUCT_ANTISYM_RULE_def, letIn, letIn, bindSuccess (safeRun okP (valid o) q),
    removeEq, removeEq, drop eq, drop (cmpSymm eq), unionEq, leftNil]
  rfl

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [] (h_equation p q)) :=
  (Facts.DEDUCT_ANTISYM_RULE_thm _ _ _ _ _ _
    ⟨assumed okIdX okIdX rfl,assumed okIdY okIdY rfl,valid o,deductRun o⟩).2 _ rfl

/- ALPHA_THM renames a hypothesis and the conclusion together. Repeated
   hypotheses merge. Leaving a hypothesis out must fail. -/
private theorem renamed : h_list_to_hypset [q,q] [] = [q] := by
  rw [h_list_to_hypset, h_list_to_hypset, h_list_to_hypset]
  simp only [unionEq]
  rw [rightNil, mergeEQ [] [] (cmpSelf q), leftNil]

private theorem alphaRun (o) : h_ALPHA_THM (.Sequent [p] p) ([q,q],q) (state o) =
    (.success (.Sequent [q] q),state o) := by
  have terms : every OK [q] := fun _ h => List.mem_singleton.mp h ▸ okQ
  have bool : every (fun t => h_type_eq t h_bool_ty) ([q].map h_typeof) :=
    fun _ h => List.mem_singleton.mp h ▸ (typeEq _ _).mpr rfl
  have cover : every (fun t => existsIn (h_aconv t) [q]) [p] :=
    fun _ h => ⟨q,List.mem_cons_self,List.mem_singleton.mp h ▸ alike⟩
  rw [Monadic.Facts.ALPHA_THM_def, cond, ite_eq_left alike, letIn, renamed, cond, ite_eq_left cover,
    bindSuccess (mapTypes (valid o) _ terms), cond, ite_eq_left bool]
  rfl

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [q] q) :=
  (Facts.ALPHA_THM_thm _ _ _ _ _ _ _ ⟨assumed okIdX okIdX rfl,
    fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ okQ) fun h => List.mem_singleton.mp h ▸ okQ,
    okQ,valid o,alphaRun o⟩).2 _ rfl

example (o) : h_ALPHA_THM (.Sequent [p] p) ([],q) (state o) = (raise "ALPHA_THM",state o) := by
  have no : ¬ every (fun t => existsIn (h_aconv t) []) [p] :=
    fun h => (h p List.mem_cons_self).elim fun _ k => nomatch k.1
  rw [Monadic.Facts.ALPHA_THM_def, cond, ite_eq_left alike, letIn, h_list_to_hypset, cond,
    ite_eq_right no]
  rfl

end Hol2Lean.Candle.Monadic.Tests.Rules
