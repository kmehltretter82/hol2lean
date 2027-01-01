import Hol2Lean.CakeML.Canonical
import Hol2Lean.CakeML.Certificates

namespace Hol2Lean.CakeML.Forms
open Candle Candle.Faithful Store
export Lib (cond)

def cakeFunctions : Statements.Export where
  article := include_str "../../experiments/statements/cakeFunctions.art"
  names := include_str "../../experiments/statements/cakeFunctions.names"
  schemes := include_str "../../experiments/statements/cakeFunctions.tsv"

def cakeFunctionLookup : Statements.Export where
  article := include_str "../../experiments/statements/cakeFunctionLookup.art"
  names := include_str "../../experiments/statements/cakeFunctionLookup.names"
  schemes := include_str "../../experiments/statements/cakeFunctionLookup.tsv"

def cakeCanonical : Statements.Export where
  article := include_str "../../experiments/statements/cakeCanonical.art"
  names := include_str "../../experiments/statements/cakeCanonical.names"
  schemes := include_str "../../experiments/statements/cakeCanonical.tsv"

def articles := [("cakeFunctions",cakeFunctions), ("cakeFunctionLookup",cakeFunctionLookup),
  ("cakeCanonical",cakeCanonical)]

def symbols : Statements.Symbols :=
  -- Expose the specialized targets in the report. The projection check
  -- proves that these values agree with the general table at every model.
  let vocab := Source.vocabulary.map fun (n,v) => (n,match n with
    | "HOL4.typeSystem.type_e" => "Expressions.typeE model"
    | "HOL4.typeSystem.type_funs" => "Functions model"
    | _ => v.replace "typeV model" "typeV model.toStatic")
  {Statements.symbols (articles.map Prod.snd) Source.operators
    (("HOL4.semanticPrimitives.find_recfun","findRec") :: vocab) with model := some ``Expressions}

def checkedTable := Forms.symbols.table `Hol2Lean.CakeML.Forms.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable Forms.symbols
end Table

private def casesProof := "intro Γ Δ fs bs
  apply propext
  constructor
  · intro h
    change Functions model Γ Δ fs bs at h
    cases h with
    | nil => exact .inl ⟨rfl,rfl,True.intro⟩
    | cons free typed tail fresh =>
      exact .inr ⟨_,_,_,_,_,_,_,rfl,rfl,free,typed,tail,fresh⟩
  · rintro (⟨rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,rfl,rfl,free,typed,tail,fresh⟩)
    · exact Functions.nil
    · exact Functions.cons free typed tail fresh"

private def formsProof := "repeat' apply And.intro
  all_goals
    intro h
    have ok : ctOK _v1 := by first | exact h.2 | exact h.2.1
    have form := canonical (X := model) h.1 ok (by simp only [Tint,Tchar,Tstring,Tword8,Tword64,
      Tdouble,Ttup,Tfn,Tref,Tword8array,Tarray,Tvector,Primitive]; decide)
    cases form
  case ref hk =>
    obtain ⟨v,hv,typed⟩ := reference h.2.2 hk
    exact ⟨_,v,rfl,hv,typed⟩
  case bytes hk =>
    obtain ⟨v,hv,typed⟩ := readTyped h.2.2 hk
    cases v <;> first | exact ⟨_,_,rfl,hv,hk⟩ | exact False.elim typed
  case array hk =>
    obtain ⟨v,hv,typed⟩ := readTyped h.2.2 hk
    cases v <;> first | exact ⟨_,_,rfl,hv,typed,hk⟩ | exact False.elim typed
  case closure => exact .inl ⟨_,_,_,rfl⟩
  case recclosure => exact .inr ⟨_,_,_,rfl⟩
  case tuple len => exact ⟨_,rfl,len⟩
  case vector typed => exact ⟨_,rfl,typed⟩
  all_goals exact ⟨_,rfl⟩"

private def proofs : List (String × String) := [
  ("type_funs_nil","exact fun _ _ _ => Functions.nil"),
  ("type_funs_cons","exact fun _ _ _ _ _ _ _ _ _ h => Functions.cons h.1 h.2.1 h.2.2.1 h.2.2.2"),
  ("type_funs_cases",casesProof),
  ("find_recfun_def","intro f fs
  cases fs with
  | nil => rfl
  | cons p _ => rcases p with ⟨_,_,_⟩; rfl"),
  ("type_funs_Tfn","exact fun _ _ _ _ _ _ _ h => Functions.shape (X := model) h.1 h.2"),
  ("type_funs_lookup","exact fun _ _ _ _ _ _ _ h => Functions.lookup (X := model) h.2 h.1"),
  ("type_funs_find_recfun","exact fun _ _ _ _ _ _ _ _ h => Functions.find (X := model) h.2 h.1"),
  ("type_recfun_lookup","exact fun _ _ _ _ _ _ _ _ _ _ h =>
    Functions.bodyTyped (X := model) h.2.1 h.1 h.2.2"),
  ("prim_canonical_values_thm",formsProof)]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Forms.checkedTable
  for x in [cakeFunctions, cakeFunctionLookup, cakeCanonical] do
    Statements.proveAll x T proofs

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept checkedTable)
    (articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Forms,[]⟩)
    [.parameter "HOL4.typeSystem.type_e" "Expression body typing supplied by Expressions.typeE",
     .specification "HOL4.typeSystem.type_funs" ["type_funs_nil","type_funs_cons","type_funs_cases"]]
    [provider, ← ofExcept Operations.checkedTable, ← ofExcept Environment.checkedTable,
      ← ofExcept Source.checkedTable] (project := ``Expressions.toStatic)

end Hol2Lean.CakeML.Forms
