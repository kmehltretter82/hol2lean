import Hol2Lean.Candle.Monadic.Comparison
import Hol2Lean.Candle.Monadic.Proof
import Hol2Lean.Candle.Source
import Tests.CandleSyntax

namespace Hol2Lean.Candle.Monadic.Tests
open Lean Elab Command
open Synth (H_term H_type)

/- Count source facts, certificates and proofs separately. In particular
   every public operation must occur in a checked defining equation. -/
private def checkFacts (space : Name) (facts : List (String × Hol2Lean.Seq)) : CommandElabM Unit := do
  for (n, s) in facts do
    let decl := space ++ n.toName
    let src ← getConstInfo (decl ++ `source)
    unless src.value! == toExpr s.goal do throwError "wrong article term for {n}"
    for suffix in [`means, `holds] do
      let .thmInfo _ ← getConstInfo (decl ++ suffix) | throwError "missing checked {suffix} for {n}"

run_cmd do
  let p ← ofExcept plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Table)
  let all ← ofExcept (kernel.read T)
  let lib ← ofExcept (library.read T)
  let internal := internalFacts p
  let publicFacts := all.filter fun (n,_) => !internal.contains n
  let names := p.defs.flatMap fun d => d.name :: d.partners
  unless p.datatypes.length == 3 && p.constructors.length == 4 && names.length == 134 &&
      names.Nodup && p.defs.length == 131 do throwError "changed kernel definitions"
  unless all.length == 224 && internal.length == 14 && publicFacts.length == 210 &&
      (otherNames p).length == 57 && (publicFacts.filter (·.1.endsWith "_ind")).length == 33 &&
      lib.length == 28 do throwError "changed kernel coverage"
  checkFacts `Hol2Lean.Candle.Monadic.Facts publicFacts
  checkFacts `Hol2Lean.Candle.Monadic.Library lib
  -- The general certificates use choice. The direct REFL proofs are choice-free.
  for n in [``typeOf_agrees, ``safeMkEq_agrees, ``REFL_agrees, ``REFL_sound] do
    for a in ← liftCoreM (collectAxioms n) do
      unless [``propext, ``Quot.sound].contains a do throwError "{n} uses {a}"

/- Mapping the strict comparison to the non-strict comparison has the
   right type. The kernel must still reject this attempted alignment. -/
set_option Elab.async false in
run_cmd do
  let T ← ofExcept ((← ofExcept plan).symbols.table `Hol2Lean.Candle.Monadic.Table)
  let index (op : String) := T.constants.findIdx? fun
    | .declared n .. => n == "HOL4.mlstring." ++ op
    | _ => false
  let some i := index "mlstring_lt" | throwError "missing mlstring_lt"
  let some j := index "mlstring_le" | throwError "missing mlstring_le"
  Faithful.Controls.rejects "(kernel)" (Alignment.agree T i T j)
  let swapped := T.constants.set i T.constants[j]! |>.set j T.constants[i]!
  Faithful.Controls.rejects "mismatched table slot" (Alignment.checkSlots {T with constants := swapped})

/- Identity satisfies permutation for every list but leaves [1, 0] unsorted.
   Both properties are mandatory, even if the remaining one is proved. -/
example : (∀ xs : List Nat, xs.Perm (id xs)) ∧ ¬Lib.sorted Nat.le (id [1,0]) :=
  ⟨List.Perm.refl, fun h => Nat.not_succ_le_zero _ h.1⟩

run_cmd do
  let L ← ofExcept checkedLibrary
  let S ← ofExcept ((← ofExcept Synth.plan).symbols.table `Hol2Lean.Candle.Synth.Table)
  for law in ["mllist_sort_PERM", "mllist_sort_SORTED"] do
    Faithful.Controls.rejects ("missing obligation " ++ law) (Alignment.audit L
      [⟨"holKernelLibrary", library, `Hol2Lean.Candle.Monadic.Library, [law]⟩] libraryRules [S])
  Faithful.Controls.rejects "missing justification" (ofExcept
    (Alignment.validate (.arbitrary "HOL4.bool.ARB" "") []))

example (r : H_hol_refs) (f : Nat → Prop) :
    stExBind (h_set_oracle f) (fun _ => h_get_oracle) r =
      ((Exc.success f : Exc _ H_hol_exn), h_oracle_fupd (Lib.const f) r) := by
  cases r <;> rfl

example (r : H_hol_refs) (n : MLString) (a : H_type) :
    h_REFL (.Var n a) r =
      (.success (.Sequent [] (.Comb (.Comb (.Const (lit "=") (h_mk_fun_ty a (h_mk_fun_ty a h_bool_ty)))
        (.Var n a)) (.Var n a))), r) := by
  simp only [h_REFL, h_safe_mk_eq, h_type_of]
  rfl

example (r : H_hol_refs) (n : MLString) (a : H_type) (t : H_term) :
    h_REFL (.Abs (.Const n a) t) r = (.failure (.Failure (lit "match")), r) := by
  simp only [h_REFL, h_safe_mk_eq, h_type_of, Synth.h_term_CASE]
  rfl

/- The pre-REFL slice has a real mix of new proofs and open claims. -/
run_cmd do
  let p ← ofExcept Proof.plan
  let T ← ofExcept (p.symbols.table `Hol2Lean.Candle.Monadic.Proof.Table)
  let earlier ← ofExcept (Proof.source.read T)
  let all ← ofExcept (Proof.complete.read T)
  unless earlier.length == 65 && all.length == 132 && p.defs.length == 8 do
    throwError "changed holKernelProof inventory"
  for (n,s) in earlier do
    unless all.lookup n == some s do throwError "changed prefix sequent {n}"
  let proved := Proof.proofList p |>.map Prod.fst
  for n in ["term_type", "type_of_thm", "type_of_has_type", "safe_mk_eq_thm"] do
    unless proved.contains n do throwError "expected a checked typing proof for {n}"
  for n in ["TERM", "THM", "type_cmp_thm", "term_cmp_thm", "orda_eq_ORDA",
            "term_union_eq_TERM_UNION", "term_remove_eq_TERM_REMOVE", "aconv_thm",
            "TYPE", "THM_sequent_ok_syn"] do
    unless proved.contains n do throwError "expected a checked proof of {n}"
  -- INST and INST_TYPE remain open. The report counts all 13 contracts.
  for n in ["REFL", "TRANS", "SYM", "ASSUME", "PROVE_HYP", "MK_COMB", "ABS", "BETA",
            "EQ_MP", "DEDUCT_ANTISYM_RULE", "ALPHA_THM"] do
    let thm := n ++ "_thm"
    unless proved.contains thm do throwError "expected a certified contract {thm}"
    let d := `Hol2Lean.Candle.Monadic.Proof.Facts ++ thm.toName
    for a in [d, d ++ `holds] do discard <| Statements.checkedAxioms a
  let target ← ofExcept (Proof.reflExport.read T)
  unless target == [("REFL_thm", Source.expected)] do
    throwError "expected the original Candle REFL_thm sequent"
  let trans ← ofExcept (Proof.transExport.read T)
  unless trans == [("TRANS_thm", Source.expectedTrans)] do
    throwError "expected the original Candle TRANS_thm sequent"
  for (n,s) in target ++ trans do
    unless all.lookup n == some s do throwError "changed standalone export {n}"
  for n in [``Proof.reflResult, ``Proof.reflDerivable, ``Proof.contextTheoryOk,
            ``Proof.transDerivable, ``Proof.Facts.THM_sequent_ok_syn.holds, ``Proof.Facts.TYPE.holds,
            ``Proof.Facts.term_remove_eq_TERM_REMOVE.holds] do
    discard <| Statements.checkedAxioms n
  checkFacts `Hol2Lean.Candle.Monadic.Proof.Facts (all.filter fun (n,_) => proved.contains n)
  for (n,_) in all do
    if Proof.internal.contains n || proved.contains n then continue
    let d := `Hol2Lean.Candle.Monadic.Proof.Facts ++ n.toName
    let .defnInfo _ ← getConstInfo d | throwError "expected an open statement for {n}"
    if (← getEnv).contains (d ++ `holds) then throwError "unexpected proof of {n}"

/- Exercise the generated invariant on (λx. x) x and the resulting
   equality, with an arbitrary oracle in the initial kernel state. -/
namespace Initial
open Proof
open Synth (h_init_ctxt)

noncomputable def state (oracle : Nat → Prop) : H_hol_refs :=
  .hol_refs (tys h_init_ctxt) (tms h_init_ctxt) [] h_init_ctxt oracle

theorem valid (oracle) : h_STATE h_init_ctxt (state oracle) :=
  ⟨rfl, Lib.Rtc.refl, rfl, rfl, rfl⟩

private def a := H_type.Tyvar (lit "A")
private def x := H_term.Var (lit "x") a
private def app := H_term.Comb (.Abs x x) x

private theorem typed : h_TERM h_init_ctxt app :=
  let ty : h_TYPE h_init_ctxt a := (Synth.Syntax.type_ok_def.1 _ _).mpr trivial
  let vx : h_TERM h_init_ctxt x := ty
  let var := Synth.Syntax.has_type_rules.1 (lit "x") a
  let abs := Synth.Syntax.has_type_rules.2.2.2 a (lit "x") a x var
  ⟨⟨_, _, rfl, ty, vx⟩, vx, a, Synth.Syntax.has_type_rules.2.2.1 a a _ _ ⟨abs, var⟩⟩

example (o) : h_type_of app (state o) = (.success a, state o) :=
  let e := Proof.Facts.type_of_thm h_init_ctxt (state o) app ⟨typed, valid o⟩
  let eq := (Proof.Facts.term_type h_init_ctxt app ⟨Lib.Rtc.refl,typed⟩).1
  e.trans (congrArg (fun ty => (Exc.success ty, state o)) eq)

example (o) : h_REFL app (state o) =
    (.success (.Sequent [] (Synth.h_equation app app)), state o) ∧
    h_TERM h_init_ctxt (Synth.h_equation app app) :=
  reflResult typed (valid o)

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [] (Synth.h_equation app app)) :=
  let run := (reflResult typed (valid o)).1
  (Proof.Facts.REFL_thm h_init_ctxt app (state o) _ _ ⟨typed, valid o, run⟩).2 _ rfl

example (o) : h_type_of (Synth.h_equation app app) (state o) = (.success h_bool_ty, state o) :=
  let ht := (reflResult typed (valid o)).2
  let e := Proof.Facts.type_of_thm h_init_ctxt (state o) _ ⟨ht, valid o⟩
  let eq := (Proof.Facts.term_type h_init_ctxt _ ⟨Lib.Rtc.refl, ht⟩).1
  e.trans (congrArg (fun ty => (Exc.success ty, state o)) eq)

/- Extend the state with an axiom and use REFL on the new formula. -/
example (o : Nat → Prop) :
    let p := Synth.h_equation app app
    h_THM (.NewAxiom p :: h_init_ctxt) (.Sequent [] (Synth.h_equation p p)) :=
  let p := Synth.h_equation app app
  let c := Synth.H_update.NewAxiom p :: h_init_ctxt
  let s := H_hol_refs.hol_refs (tys c) (tms c) [.Sequent [] p] c o
  let hp := (reflResult typed (valid o)).2
  let eq : h_THM h_init_ctxt (.Sequent [] p) :=
    (reflDerivable typed (valid o) (reflResult typed (valid o)).1).2 _ rfl
  let step := Synth.Syntax.updates_rules.1 h_init_ctxt p
    ⟨(sequentTyped (j := (theoryOf h_init_ctxt, [])) (t := p) eq).2.1.bool, hp⟩
  let hs : h_STATE c s := ⟨rfl, Lib.Rtc.head ⟨_,rfl,step⟩ .refl, rfl, rfl, rfl⟩
  let ht := liftTerm step p hp
  (Proof.Facts.REFL_thm c p s _ _ ⟨ht,hs,(reflResult ht hs).1⟩).2 _ rfl

/- Both premises have a hypothesis. The middle terms are alpha-equivalent
   but syntactically different, so a structural equality check would fail. -/
namespace Trans
open Synth (h_equation h_TERM_UNION)
private def y := H_term.Var (lit "y") a
private def leftId := H_term.Abs x x
private def rightId := H_term.Abs y y
private noncomputable def f := H_term.Var (lit "f") (h_mk_fun_ty a a)
private noncomputable def g := H_term.Var (lit "g") (h_mk_fun_ty a a)
private noncomputable def p := h_equation f leftId
private noncomputable def q := h_equation rightId g

private theorem assumeEq {u v} (hu : h_TERM h_init_ctxt u) (hv : h_TERM h_init_ctxt v)
    (e : Synth.h_typeof u = Synth.h_typeof v) :
    h_THM h_init_ctxt (.Sequent [h_equation u v] (h_equation u v)) :=
  let ok := eqTerm initStd hu hv e
  Synth.Syntax.proves_ASSUME _ (theoryOf h_init_ctxt) ⟨initial,(typing initStd _ ok).1,ok⟩

private theorem middle : h_aconv leftId rightId := by
  let ty : h_TYPE h_init_ctxt a := varOk _ _
  have hx : h_TERM h_init_ctxt leftId := ⟨_,_,rfl,ty,ty⟩
  have hy : h_TERM h_init_ctxt rightId := ⟨_,_,rfl,ty,ty⟩
  rw [aconvEq hx hy]
  exact Synth.Syntax.RACONV_rules.2.2.2 [] x y x y
    ⟨rfl,Synth.Syntax.RACONV_rules.1 _ _ _ _ _ (.inl rfl)⟩

private theorem ordered : h_term_union [p] [q] = [p,q] := by
  have lt : Synth.h_ORDA [] p q = .lt := by
    change Synth.h_ORDA [] (.Comb (.Comb (equals (h_mk_fun_ty a a)) f) leftId)
      (.Comb (.Comb (equals (h_mk_fun_ty a a)) rightId) g) = .lt
    simp [Synth.h_ORDA, equals, termSelf, f, rightId, Lib.letIn, cond]
  rw [unionEq, h_TERM_UNION]
  simp [lt, Lib.letIn, cond, h_TERM_UNION]

example (o : Nat → Prop) : h_THM h_init_ctxt (.Sequent [p,q] (h_equation f g)) := by
  let ty : h_TYPE h_init_ctxt a := varOk _ _
  let arr := arrowOK initStd ty ty
  have first : h_THM h_init_ctxt (.Sequent [p] p) :=
    assumeEq (u := f) (v := leftId) arr ⟨_,_,rfl,ty,ty⟩ rfl
  have second : h_THM h_init_ctxt (.Sequent [q] q) :=
    assumeEq (u := rightId) (v := g) ⟨_,_,rfl,ty,ty⟩ arr rfl
  have run : h_TRANS (.Sequent [p] (h_equation f leftId))
      (.Sequent [q] (h_equation rightId g)) (state o) =
      (.success (.Sequent [p,q] (h_equation f g)),state o) := by
    rw [transOnEquations [p] [q] f leftId rightId g, cond, ite_eq_left middle, ordered]
    rfl
  exact (Proof.Facts.TRANS_thm h_init_ctxt _ _ (state o) _ _
    ⟨first,second,valid o,run⟩).2 _ rfl

example (s) : h_TRANS (.Sequent [] (h_equation x x)) (.Sequent [] (h_equation y y)) s =
    (.failure (.Failure (lit "TRANS")),s) := by
  have ne : x ≠ y := by
    intro h
    exact (show lit "x" ≠ lit "y" from by decide) (H_term.Var.inj h).1
  have mismatch : ¬ h_aconv x y := by
    rw [h_aconv, Monadic.Facts.raconv_def]
    simp only [cond, ne, false_and, ↓reduceIte]
    change ¬ h_alphavars [] x y
    rwa [h_alphavars, termEq]
  rw [transOnEquations, cond, ite_eq_right mismatch]
  rfl

end Trans

end Initial
end Hol2Lean.Candle.Monadic.Tests
