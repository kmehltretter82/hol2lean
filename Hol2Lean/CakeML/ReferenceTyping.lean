import Hol2Lean.CakeML.ReferenceTable

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def proofs : List (String × String) := [
  ("arithmetic_SUB_0","simp [All]"), ("arithmetic_SUB_MONO_EQ","simp [All]"),
  ("deBruijn_inc_def","simp [All, shift, cond]"),
  ("deBruijn_subst_def","simp [All, Ref.instantiate, cond]"),
  ("opt_bind_name_def","intro x k t d
  cases x <;> rfl"),
  ("tveLookup_def","simp [All, localLookup, cond]"),
  ("lookup_varE_def","intro x d
  cases x <;> rfl"),
  ("lookup_var_def",compute),
  ("ref_expr_injective","simp [All]"), ("ref_expr_distinct","simp [All]"),
  ("ref_op_distinct","simp"), ("ref_type_op",compute),
  ("ref_type_literals","repeat' apply And.intro
  all_goals
    intro g d l t
    apply propext
    exact ⟨fun h => by cases h; rfl,fun e => by subst t; exact .lit⟩"),
  ("ref_type_var","intro g d x t
  apply propext
  constructor
  · intro h
    cases h with
    | var len free entry => exact ⟨_,_,_,len,free,entry,rfl⟩
  · rintro ⟨_,_,_,len,free,entry,rfl⟩
    exact .var len free entry"),
  ("ref_type_let","intro g d x a b t
  apply propext
  exact ⟨fun h => by cases h with | letE l r => exact ⟨_,l,r⟩,fun ⟨_,l,r⟩ => .letE l r⟩"),
  ("ref_type_fun","intro g d x e t
  apply propext
  constructor
  · intro h
    cases h with
    | fn free body => exact ⟨_,_,rfl,free,body⟩
  · rintro ⟨_,_,rfl,free,body⟩
    exact .fn free body"),
  ("ref_type_app","intro g d op es t
  apply propext
  constructor
  · intro h
    cases h with
    | app args typed free => exact ⟨_,args,typed,free⟩
  · exact fun ⟨_,args,typed,free⟩ => .app args typed free"),
  ("ref_type_es","intro g d es ts
  apply propext
  constructor
  · intro h
    cases h with
    | nil => exact .inl ⟨rfl,rfl,True.intro⟩
    | cons h t => exact .inr ⟨_,_,_,_,rfl,rfl,h,t⟩
  · rintro (⟨rfl,rfl,_⟩ | ⟨_,_,_,_,rfl,rfl,h,t⟩)
    · exact .nil
    · exact .cons h t")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [refArithmetic, refBindings, refSyntax, refTyping] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Facts
