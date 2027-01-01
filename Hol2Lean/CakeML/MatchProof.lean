import Hol2Lean.CakeML.DataProof
import Hol2Lean.Candle.Monadic.Library

namespace Hol2Lean.CakeML.Ref.Article.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem patInduct {P : Pat → Prop} (any : P .any) (var : ∀ x, P (.var x)) (lit : ∀ l, P (.lit l))
    (con : ∀ ps, (∀ p ∈ ps, P p) → ∀ k, P (.con k ps)) (ref : ∀ p, P p → P (.ref p))
    (as : ∀ p, P p → ∀ x, P (.as p x)) (or : ∀ p q, P p ∧ P q → P (.or p q))
    (typed : ∀ p, P p → ∀ t, P (.typed p t)) : ∀ p, P p :=
  Pat.rec (motive_2 := fun ps => ∀ p ∈ ps, P p) any var lit (fun k ps h => con ps h k) ref
    (fun p x h => as p h x) (fun p q h i => or p q ⟨h,i⟩) (fun p t h => typed p h t)
    nofun (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)

private def structural : List (String × String) := [
  ("bool_RES_FORALL_DEF",compute), ("option_THE_DEF",compute), ("sorting_PERM_DEF","exact Hol2Lean.Candle.Monadic.perm_def"),
  ("ast_t_11","simp [All]"), ("ast_t_distinct","simp [All]"),
  ("ast_t_induction","rintro P ⟨var,fn,tup,app⟩
  exact astInduct var (fun a b h i => fn a b ⟨h,i⟩) tup (fun ts k h => app ts h k)"),
  ("pat_11","simp [All]"), ("pat_distinct","simp [All]"),
  ("pat_induction","rintro P ⟨any,var,lit,con,ref,as,or,typed⟩
  exact patInduct any var lit con ref as or typed"),
  ("locs_11","simp [All]"), ("locs_distinct","simp [All]"),
  ("locs_induction","rintro P ⟨none,span⟩ l
  cases l
  · exact none
  · exact span _ _"),
  ("pat_bindings_def","simp [All,patNames,patsNames]"),
  ("match_expr_injective","simp [All]"), ("match_expr_distinct","simp [All]"),
  ("match_is_value","simp [All,isValue]")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [matchLibrary,matchPatterns,matchSyntax] do
    Statements.proveAll x T structural

private def patternTyping : List (String × String) := [
  ("check_freevars_ast_def","simp [All,astFree,every,listSet,holds]"),
  ("check_type_names_def","refine ⟨?_,?_,?_,?_⟩
  · simp [All,astNames]
  · simp [All,astNames,every]
  · simp [All,astNames]
  · intro ts k e
    rw [astNames]
    cases nsLookup e k <;> rfl"),
  ("type_name_subst_def","refine ⟨?_,?_,?_,?_⟩
  · simp [All,astType]
  · simp [All,astType]
  · simp [All,astType]
  · intro ts e k
    rw [astType]
    cases nsLookup e k <;> rfl"),
  ("type_p_rules","exact ⟨fun _ _ _ f => .any f,fun _ _ _ _ f => .var f,
    fun _ _ _ _ => .lit trivial,fun _ _ _ _ => .lit trivial,fun _ _ _ _ => .lit trivial,
    fun _ _ _ _ => .lit trivial,fun _ _ _ _ => .lit trivial,
    fun _ _ _ _ _ _ _ _ _ ⟨f,len,ps,entry⟩ => .con f len (specializeAlist _ _ _ ▸ ps) entry,
    fun _ _ _ _ _ ps => .tuple ps,fun _ _ _ _ _ p => .ref p,fun _ _ _ _ _ _ p => .as p,
    fun _ _ _ _ _ _ _ ⟨p,q,nd,same⟩ => .or p q nd same,
    fun _ _ _ _ _ ⟨f,names,p⟩ => .typed f names p,
    fun _ _ _ => .nil,fun _ _ _ _ _ _ _ _ ⟨p,ps⟩ => .cons p ps⟩"),
  ("type_p_ind","rintro P Q ⟨any,var,i,c,s,w,d,con,tup,ref,as,or,ann,nil,cons⟩
  have lits : ∀ n g l, literalPattern l → P n g (.lit l) (literalType l) [] := fun n g l h =>
    match l, h with
    | .int _, _ => i _ _ _ trivial
    | .char _, _ => c _ _ _ trivial
    | .str _, _ => s _ _ _ trivial
    | .word8 _, _ => w _ _ _ trivial
    | .word64 _, _ => d _ _ _ trivial
  constructor
  · intro n g p t bs h
    exact TypedPat.rec (motive_1 := fun p t bs _ => P n g p t bs) (motive_2 := fun ps ts bs _ => Q n g ps ts bs)
      (fun f => any _ _ _ f) (fun f => var _ _ _ _ f) (fun h => lits _ _ _ h)
      (fun f len _ entry ih => con _ _ _ _ _ _ _ _ _ ⟨f,len,specializeAlist _ _ _ ▸ ih,entry⟩)
      (fun _ ih => tup _ _ _ _ _ ih) (fun _ ih => ref _ _ _ _ _ ih) (fun _ ih => as _ _ _ _ _ _ ih)
      (fun _ _ nd same ih jh => or _ _ _ _ _ _ _ ⟨ih,jh,nd,same⟩)
      (fun f names _ ih => ann _ _ _ _ _ ⟨f,names,ih⟩)
      (nil _ _ trivial) (fun _ _ ih jh => cons _ _ _ _ _ _ _ _ ⟨ih,jh⟩) h
  · intro n g ps ts bs h
    exact TypedPats.rec (motive_1 := fun p t bs _ => P n g p t bs) (motive_2 := fun ps ts bs _ => Q n g ps ts bs)
      (fun f => any _ _ _ f) (fun f => var _ _ _ _ f) (fun h => lits _ _ _ h)
      (fun f len _ entry ih => con _ _ _ _ _ _ _ _ _ ⟨f,len,specializeAlist _ _ _ ▸ ih,entry⟩)
      (fun _ ih => tup _ _ _ _ _ ih) (fun _ ih => ref _ _ _ _ _ ih) (fun _ ih => as _ _ _ _ _ _ ih)
      (fun _ _ nd same ih jh => or _ _ _ _ _ _ _ ⟨ih,jh,nd,same⟩)
      (fun f names _ ih => ann _ _ _ _ _ ⟨f,names,ih⟩)
      (nil _ _ trivial) (fun _ _ ih jh => cons _ _ _ _ _ _ _ _ ⟨ih,jh⟩) h"),
  ("type_p_cases","constructor
  · intro n g p t bs
    apply propext
    constructor
    · intro h
      cases h with
      | any f => exact .inl ⟨rfl,rfl,f⟩
      | var f => exact .inr (.inl ⟨_,rfl,rfl,f⟩)
      | lit h =>
        rename_i l
        cases l with
        | int => exact .inr (.inr (.inl ⟨_,rfl,rfl,rfl,trivial⟩))
        | char => exact .inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,trivial⟩)))
        | str => exact .inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,trivial⟩))))
        | word8 => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,trivial⟩)))))
        | word64 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,rfl,rfl,rfl,trivial⟩))))))
        | float64 => exact h.elim
      | con f len ps entry =>
        rw [specializeAlist] at ps
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,_,_,rfl,rfl,f,len,ps,entry⟩)))))))
      | tuple ps => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,ps⟩))))))))
      | ref p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,p⟩)))))))))
      | as p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,rfl,p⟩))))))))))
      | or p q nd same => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨_,_,_,rfl,p,q,nd,same⟩)))))))))))
      | typed f names p => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          ⟨_,_,rfl,rfl,f,names,p⟩)))))))))))
    · rintro (⟨rfl,rfl,f⟩ | ⟨_,rfl,rfl,f⟩ | ⟨_,rfl,rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩ |
        ⟨_,rfl,rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,rfl,f,len,ps,entry⟩ | ⟨_,_,rfl,rfl,ps⟩ |
        ⟨_,_,rfl,rfl,p⟩ | ⟨_,_,_,rfl,rfl,p⟩ | ⟨_,_,_,rfl,p,q,nd,same⟩ | ⟨_,_,rfl,rfl,f,names,p⟩)
      · exact .any f
      · exact .var f
      · exact .lit trivial
      · exact .lit trivial
      · exact .lit trivial
      · exact .lit trivial
      · exact .lit trivial
      · exact .con f len (specializeAlist _ _ _ ▸ ps) entry
      · exact .tuple ps
      · exact .ref p
      · exact .as p
      · exact .or p q nd same
      · exact .typed f names p
  · intro n g ps ts bs
    apply propext
    constructor
    · intro h
      cases h with
      | nil => exact .inl ⟨rfl,rfl,rfl,trivial⟩
      | cons p ps => exact .inr ⟨_,_,_,_,_,_,rfl,rfl,rfl,p,ps⟩
    · rintro (⟨rfl,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,rfl,rfl,p,ps⟩)
      · exact .nil
      · exact .cons p ps"),
  ("type_pes_def","intro n k g d rows a t
  apply propext
  constructor
  · intro h row mem
    obtain ⟨bs,nd,p,guard,e⟩ := h row mem
    exact ⟨bs,nd,p,guard,e⟩
  · intro h row mem
    obtain ⟨bs,nd,p,guard,e⟩ := h row mem
    exact ⟨bs,nd,p,guard,e⟩"),
  ("match_type_mat","intro g d e rows t
  apply propext
  exact ⟨fun h => by cases h with | mat e ne rows => exact ⟨_,e,ne,typedRowsIff.mp rows⟩,
    fun ⟨_,e,ne,rows⟩ => .mat e ne (typedRowsIff.mpr rows)⟩"),
  ("match_type_handle","intro g d e rows t
  apply propext
  exact ⟨fun h => by cases h with | handle e ne rows => exact ⟨e,ne,typedRowsIff.mp rows⟩,
    fun ⟨e,ne,rows⟩ => .handle e ne (typedRowsIff.mpr rows)⟩"),
  ("match_type_annotation","constructor
  · intro g d e a t
    apply propext
    exact ⟨fun h => by cases h with | typed f names e => exact ⟨rfl,f,names,e⟩,
      fun ⟨eq,f,names,e⟩ => eq ▸ .typed f names e⟩
  · intro g d e l t
    apply propext
    exact ⟨fun h => by cases h with | located e => exact e,.located⟩")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Article.checkedTable
  for x in [matchPatternTyping,matchTyping] do
    Statements.proveAll x T patternTyping

end Hol2Lean.CakeML.Ref.Article.Facts
