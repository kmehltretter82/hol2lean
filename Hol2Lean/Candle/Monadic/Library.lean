import Hol2Lean.Candle.Synth.Statement
import Hol2Lean.Candle.Replay

/- The additional vocabulary for the monadic kernel. Keep the order of
   polymorphic parameters in the HOL4 signature, including failure before
   success for M_failure. -/
namespace Hol2Lean.Candle.Monadic
open Faithful Classical
export Lib (cond optionCase)

def kernel : Statements.Export where
  article := include_str "../../../experiments/statements/holKernel.art"
  names := include_str "../../../experiments/statements/holKernel.names"
  schemes := include_str "../../../experiments/statements/holKernel.tsv"

def library : Statements.Export where
  article := include_str "../../../experiments/statements/holKernelLibrary.art"
  names := include_str "../../../experiments/statements/holKernelLibrary.names"
  schemes := include_str "../../../experiments/statements/holKernelLibrary.tsv"

def ignoreBind (x : M σ α ε) (y : M σ β ε) : M σ β ε := stExBind x fun _ => y

def otherwiseM (x y : M σ α ε) : M σ α ε := fun s =>
  match x s with
  | (.success a,t) => (.success a,t)
  | (.failure _,t) => y t

def canM (f : α → M σ β ε) (x : α) : M σ Prop ε :=
  otherwiseM (ignoreBind (f x) (stExReturn True)) (stExReturn False)

def orderCase (x : Ordering) (lt eq gt : α) :=
  match x with | .lt => lt | .eq => eq | .gt => gt

def nameCase (x : MLString) (f : List UInt8 → α) := f x.bytes
def strcat (x y : MLString) := MLString.implode (x.bytes ++ y.bytes)
def stringLe (x y : List UInt8) := x = y ∨ stringLt x y
def nameLe (x y : MLString) := x = y ∨ nameLt x y
noncomputable def nameCompare (x y : MLString) :=
  cond (nameLt x y) Ordering.lt (cond (nameLe x y) Ordering.eq Ordering.gt)

def itlist (f : α → β → β) (l : List α) (b : β) := l.foldr f b
noncomputable def subtractList (l r : List α) := Lib.filter (fun x => x ∉ r) l
def transitiveR (R : α → α → Prop) := ∀ x y z, R x y ∧ R y z → R x z
def totalR (R : α → α → Prop) := ∀ x y, R x y ∨ R y x
noncomputable def sortList (R : α → α → Prop) (l : List α) :=
  l.mergeSort (fun a b => decide (R a b))

def extra : List (String × String) := [
  ("HOL4.one.one","Unit.unit"), ("HOL4.bool.literal_case","letIn"),
  ("HOL4.ml_monadBase.M_success","Exc.success"), ("HOL4.ml_monadBase.M_failure","Inputs.failure"),
  ("HOL4.ml_monadBase.exc_CASE","Inputs.excCase"), ("HOL4.ml_monadBase.st_ex_return","stExReturn"),
  ("HOL4.ml_monadBase.st_ex_bind","stExBind"), ("HOL4.ml_monadBase.st_ex_ignore_bind","ignoreBind"),
  ("HOL4.ml_monadBase.otherwise","otherwiseM"), ("HOL4.ml_monadBase.can","canM"),
  ("HOL4.ml_translator.ptr_eq","Eq"), ("HOL4.mlstring.strcat","strcat"),
  ("HOL4.mlstring.mlstring_CASE","nameCase"), ("HOL4.mlstring.mlstring_le","nameLe"),
  ("HOL4.mlstring.compare","nameCompare"), ("HOL4.string.string_le","stringLe"),
  ("HOL4.ternaryComparisons.ordering_CASE","orderCase"),
  ("HOL4.holSyntaxExtra.itlist","itlist"), ("HOL4.holSyntaxExtra.INSERT_LIST","listInsert"),
  ("HOL4.holSyntaxExtra.SUBTRACT_LIST","subtractList"), ("HOL4.holSyntaxExtra.UNION_LIST","listUnion"),
  ("HOL4.relation.total","totalR"), ("HOL4.relation.transitive","transitiveR"),
  ("HOL4.mllist.sort","sortList")]

def base : Check Statements.Symbols := do
  let orig := (← Synth.plan).symbols
  let ops := orig.operators ++ [("HOL4.one.one",0,"Unit"), ("HOL4.ml_monadBase.exc",2,"Exc")]
  return Statements.symbols [kernel,library] ops (orig.constants ++ extra)

private theorem copies (a : α) : ∀ l : List α,
    Lib.filter (a = ·) l = List.replicate (l.count a) a
  | [] => rfl
  | x :: l => by
    have ih := copies a l
    by_cases h : a = x <;> simp [Lib.filter, h, eq_comm, List.replicate_succ] at ih ⊢ <;> exact ih

theorem perm_def (l k : List α) : l.Perm k = (∀ a, Lib.filter (a = ·) l = Lib.filter (a = ·) k) := by
  simp only [List.perm_iff_count, copies]
  exact propext ⟨fun h a => congrArg (List.replicate · a) (h a),
    fun h a => by simpa using congrArg List.length (h a)⟩

private theorem ofPairwise {R : α → α → Prop} : ∀ {l : List α},
    l.Pairwise R → sorted R l
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, .cons h t => ⟨h _ List.mem_cons_self, ofPairwise t⟩

theorem sorted_sortList (R : α → α → Prop) (l : List α) (h : transitiveR R ∧ totalR R) :
    sorted R (sortList R l) := by
  apply ofPairwise
  have pair := List.pairwise_mergeSort (le := fun a b => decide (R a b))
    (fun a b c u v => decide_eq_true (h.1 a b c ⟨of_decide_eq_true u, of_decide_eq_true v⟩))
    (fun a b => by simpa using h.2 a b) l
  simpa [sortList] using pair

open Standard Synth

private def computeProof := "repeat' first | rfl | apply And.intro | intro"

private def bindProof (fn : String) := s!"intro x y
  funext s
  simp only [{fn}, stExBind, pairCase]
  cases h : x s with
  | mk r t => cases r <;> rfl"

def libraryProofs : List (String × String) := [
  ("bool_literal_case_DEF", "rfl"), ("one_one", "exact fun _ => rfl"),
  ("ml_translator_ptr_eq_def",computeProof), ("ml_monadBase_exc_11","simp [All, Inputs.failure]"),
  ("ml_monadBase_exc_distinct","simp [All, Inputs.failure]"),
  ("ml_monadBase_exc_induction","intro P h x\n  cases x <;> simp_all [All, Inputs.failure]"),
  ("ml_monadBase_exc_case_def",computeProof), ("ml_monadBase_st_ex_return_def",computeProof),
  ("ml_monadBase_st_ex_bind_def", bindProof "stExBind"),
  ("ml_monadBase_st_ex_ignore_bind_def", bindProof "ignoreBind"),
  ("ml_monadBase_otherwise_def", bindProof "otherwiseM"), ("ml_monadBase_can_def",computeProof),
  ("holSyntaxExtra_INSERT_LIST_def","intro x l\n  by_cases h : x ∈ l <;> simp [listInsert, cond, holds, listSet, h]"),
  ("holSyntaxExtra_SUBTRACT_LIST_def",computeProof),
  ("holSyntaxExtra_UNION_LIST_def",computeProof), ("holSyntaxExtra_itlist_def","intro l f b\n  cases l <;> rfl"),
  ("mlstring_strcat_thm","rfl"), ("mlstring_compare_thm","rfl"), ("mlstring_mlstring_le_thm",computeProof),
  ("mlstring_mlstring_case_def",computeProof), ("string_string_le_def",computeProof),
  ("ternaryComparisons_ordering_case_def",computeProof), ("relation_transitive_def",computeProof),
  ("relation_total_def",computeProof), ("sorting_PERM_DEF","exact perm_def"),
  ("mllist_sort_PERM","exact fun R l => (List.mergeSort_perm l _).symm"),
  ("mllist_sort_SORTED","exact sorted_sortList"), ("option_option_case_def",computeProof)]

namespace Library
set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let s ← ofExcept base
  let s := {s with schemes := Monadic.library.schemes}
  Statements.defineTable s
  let T ← ofExcept (s.table (← getCurrNamespace))
  Statements.proveAll Monadic.library T libraryProofs
end Library
end Hol2Lean.Candle.Monadic
