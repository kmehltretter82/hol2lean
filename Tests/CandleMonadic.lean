import Hol2Lean.Candle.Monadic.Comparison
import Hol2Lean.Candle.Monadic.Proof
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
  let all ← ofExcept (Proof.source.read T)
  unless all.length == 65 && p.defs.length == 8 do throwError "changed holKernelProof slice"
  let proved := Proof.proofList p |>.map Prod.fst
  checkFacts `Hol2Lean.Candle.Monadic.Proof.Facts (all.filter fun (n,_) => proved.contains n)
  for (n,_) in all do
    if Proof.internal.contains n || proved.contains n then continue
    let d := `Hol2Lean.Candle.Monadic.Proof.Facts ++ n.toName
    let .defnInfo _ ← getConstInfo d | throwError "expected an open statement for {n}"
    if (← getEnv).contains (d ++ `holds) then throwError "unexpected proof of {n}"

end Hol2Lean.Candle.Monadic.Tests
