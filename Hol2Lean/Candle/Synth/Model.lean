import Hol2Lean.Definitions
import Hol2Lean.Candle.Faithful.Lemmas

namespace Hol2Lean.Candle.Synth
open Faithful Standard
export Lib (cond)

def termination : Statements.Export where
  article := include_str "../../../experiments/statements/holSyntaxTermination.art"
  names := include_str "../../../experiments/statements/holSyntaxTermination.names"
  schemes := include_str "../../../experiments/statements/holSyntaxTermination.tsv"

def measureOf (f : α → Nat) : α → α → Prop := invImage Nat.lt f

theorem wf_def (R : α → α → Prop) :
    WellFounded R ↔ ∀ B : α → Prop, (∃ w, B w) → ∃ m, B m ∧ ∀ b, R b m → ¬ B b := by
  constructor
  · intro h B ⟨w, hw⟩
    exact Classical.byContradiction fun no => h.fix (C := fun x => ¬ B x)
      (fun x ih hx => no ⟨x, hx, fun b r => ih b r⟩) w hw
  · intro h
    refine ⟨fun a => Classical.byContradiction fun ha => ?_⟩
    obtain ⟨m, hm, k⟩ := h (fun x => ¬ Acc R x) ⟨a, ha⟩
    exact hm ⟨m, fun b r => Classical.byContradiction (k b r)⟩

theorem listSize_mem {f : α → Nat} {l : List α} {x : α} (h : x ∈ l) : f x < listSize f l := by
  induction l with
  | nil => cases h
  | cons a l ih => cases h with
    | head => simp only [listSize]; omega
    | tail _ h => have := ih h; simp only [listSize]; omega

theorem listSize_wfParam (f : α → Nat) (l : List α) :
    listSize f (wfParam l) = listSize (fun x : {x // x ∈ l} => f x.1) l.attach := by
  simp only [wfParam]
  suffices ∀ (k : List α) (h : ∀ x ∈ k, x ∈ l), listSize f k = listSize (fun x : {x // x ∈ l} => f x.1) (k.attachWith _ h) from
    this l fun _ h => h
  intro k h
  induction k with
  | nil => rfl
  | cons a k ih => simp only [listSize, List.attachWith_cons]; rw [ih fun x hx => h x (.tail _ hx)]

/- Termination proofs rewrite with these two instead of unfolding the
   definitions. Standard Lean then applies `p` and `f` to their arguments, so
   that `x ∈ l` and the value of `x` stay in reach. -/
theorem every_wf (p : α → Prop) (l : List α) : every p l = ∀ x ∈ l, p x := rfl
theorem letIn_wf (f : α → β) (x : α) : letIn f x = f x := rfl

theorem add_eq (x y : Nat) : Nat.add x y = x + y := rfl

private def nested := "simp only [compose, id, h_type_size, add_eq]
  have := listSize_mem (f := h_type_size) ‹_ ∈ _›
  omega"
private def termSizeDecrease := "all_goals subst_vars
  all_goals simp only [uncurry, listSize, h_term_size, add_eq, id, bit1] <;> omega"

def config : Definitions.Config where
  theory := "HOL4.holSyntax"
  base := Statements.symbols [library, definitions, termination]
    (operators.filter fun (k,_,_) => !k.startsWith "HOL4.holSyntax.")
    ((symbols.filter fun (k,_) => !k.startsWith "HOL4.holSyntax." && k != "HOL4.relation.WF") ++
      [("HOL4.relation.WF","WellFounded"), ("HOL4.prim_rec.measure","measureOf")])
  datatypes := ["type", "term", "update"]
  aliases := [("===","equation"), ("|-","proves")]
  internal := ["update_ABS","update_REP","update_CONS"]
  incomplete := ["dest_var_def"]
  specifications := ["VARIANT_PRIMES_def"]
  decreasing := [
    ("type_size_def", "simp only [H_type.Tyapp.sizeOf_spec]
  have := List.sizeOf_lt_of_mem (‹{x // x ∈ _b1}›.property)
  omega")]
  measureTactics := [
    ("HOL4.holSyntax.type_size", nested),
    ("HOL4.holSyntax.term_size", termSizeDecrease),
    ("HOL4.holSyntax.sizeof", "all_goals simp only [compose, h_sizeof, renameSize, add_eq, id, bit1, bit2] <;> omega")]

def plan := Definitions.generate config definitions termination

attribute [local wf_preprocess] every_wf letIn_wf listSize_wfParam
-- The last group uses the size lemma for renamings proved below.
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  elaborateDeclarations p.types
  Definitions.emit (p.defs.takeWhile (·.fact != "INST_CORE_def"))

def Renaming (i : List (H_term × H_term)) := ∀ p ∈ i, ∃ n a, p.1 = H_term.Var n a

theorem Renaming.cons {i} (h : Renaming i) (n a v) :
    Renaming ((.Var n a,v)::i) :=
  fun p m => (List.mem_cons.mp m).elim
    (fun e => ⟨n,a,congrArg Prod.fst e⟩) (h p)

theorem Renaming.restricted {i} (h : Renaming i) (f) : Renaming (Lib.filter f i) :=
  fun p m => h p (List.mem_filter.mp m).1

theorem Renaming.lookup (n a) : ∀ {i}, Renaming i →
    ∃ x b, revAssocd (.Var n a) i (.Var n a) = H_term.Var x b
  | [], _ => ⟨_,_,rfl⟩
  | p :: l, h => by
    by_cases e : p.2 = H_term.Var n a
    · simpa only [revAssocd, e, ite_true] using h p List.mem_cons_self
    · simpa only [revAssocd, e, ite_false] using
        Renaming.lookup n a (i := l) (fun q m => h q (.tail _ m))

theorem renamingSize : ∀ t {i}, Renaming i → h_sizeof (h_VSUBST i t) = h_sizeof t
  | .Var n a, _, h => by
    obtain ⟨x,b,e⟩ := h.lookup n a
    rw [h_VSUBST, e]; rfl
  | .Const .., _, _ => rfl
  | .Comb f x, _, h => by rw [h_VSUBST, h_sizeof, renamingSize f h, renamingSize x h]; rfl
  | .Abs v t, i, h => by
    simp only [h_VSUBST, letIn, uncurry, cond]
    split
    · exact congrArg (2 + ·) (renamingSize t ((h.restricted _).cons _ _ _))
    · exact congrArg (2 + ·) (renamingSize t (h.restricted _))

theorem renameSize (x y a t) :
    h_sizeof (h_VSUBST [(.Var y a,.Var x a)] t) = h_sizeof t :=
  renamingSize t ((show Renaming [] from fun _ h => nomatch h).cons _ _ _)

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let p ← ofExcept plan
  Definitions.emit (p.defs.dropWhile (·.fact != "INST_CORE_def"))

end Hol2Lean.Candle.Synth
