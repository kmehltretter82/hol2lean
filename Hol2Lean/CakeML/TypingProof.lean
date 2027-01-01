import Hol2Lean.CakeML.Source
import Hol2Lean.CakeML.ValueInduction

namespace Hol2Lean.CakeML.Source.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def rules := "exact ⟨
    fun _ _ _ _ => roll .int, fun _ _ _ _ => roll .char, fun _ _ _ _ => roll .str,
    fun _ _ _ _ => roll .word8, fun _ _ _ _ => roll .word64, fun _ _ _ _ => roll .float64,
    fun _ _ _ _ names _ _ fields _ h => roll (.con (names := names) (fields := fields) h),
    fun _ _ _ _ _ h => roll (.tuple h),
    fun _ _ _ _ Γ Δ _ _ _ _ h => roll (.closure (Γ := Γ) (Δ := Δ) h),
    fun _ _ _ _ _ _ _ Γ Δ bs h => roll (.recclosure (Γ := Γ) (Δ := Δ) (bs := bs) h),
    fun _ _ _ _ _ h => roll (.ref h), fun _ _ _ _ h => roll (.bytes h),
    fun _ _ _ _ _ h => roll (.array h), fun _ _ _ _ _ h => roll (.vector h)⟩"

private def induct := "rintro P ⟨i,ch,st,w8,w64,d,con,tup,cl,reccl,ref,bytes,arr,vec⟩ n c s v t h
  apply h P
  intro n c s v t step
  cases step with
  | int => exact i _ _ _ _
  | char => exact ch _ _ _ _
  | str => exact st _ _ _ _
  | word8 => exact w8 _ _ _ _
  | word64 => exact w64 _ _ _ _
  | float64 => exact d _ _ _ _
  | @con _ _ _ vs names args fields tag idx ht => exact con _ _ _ vs names tag args fields idx ht
  | tuple ht => exact tup _ _ _ _ _ ht
  | @closure _ _ _ e Γ Δ x body a b ht => exact cl _ _ _ e Γ Δ x body a b ht
  | @recclosure _ _ _ e fs x t Γ Δ bs ht => exact reccl _ _ _ e fs x _ Γ Δ bs ht
  | ref ht => exact ref _ _ _ _ _ ht
  | bytes ht => exact bytes _ _ _ _ ht
  | array ht => exact arr _ _ _ _ _ ht
  | vector ht => exact vec _ _ _ _ _ ht"

/-- The order here is the disjunction in type_v_cases. The recursive closure
    rule quantifies over the output type directly, so has no type equality. -/
private def branches : List (String × String) := [
  ("int", "_,rfl,rfl"), ("char", "_,rfl,rfl"), ("str", "_,rfl,rfl"),
  ("word8", "_,rfl,rfl"), ("word64", "_,rfl,rfl"), ("float64", "_,rfl,rfl"),
  ("@con _ _ _ vs names args fields tag idx ht", "vs,names,tag,args,fields,idx,rfl,rfl,ht"),
  ("tuple ht", "_,_,rfl,rfl,ht"),
  ("@closure _ _ _ e Γ Δ x body a b ht", "e,Γ,Δ,x,body,a,b,rfl,rfl,ht"),
  ("@recclosure _ _ _ e fs x t Γ Δ bs ht", "e,fs,x,Γ,Δ,bs,rfl,ht"),
  ("ref ht", "_,_,rfl,rfl,ht"), ("bytes ht", "_,rfl,rfl,ht"),
  ("array ht", "_,_,rfl,rfl,ht"), ("vector ht", "_,_,rfl,rfl,ht")]

private def invert :=
  let arms := branches.zipIdx.map fun ((name,args),i) =>
    let dirs := String.join (List.replicate i "right; ") ++
      (if i + 1 == branches.length then "" else "left; ")
    s!"    | {name} => {dirs}exact ⟨{args}⟩"
  "intro n c s v t
  apply propext
  constructor
  · intro h
    cases unroll h with
" ++ String.intercalate "\n" arms ++ "
  · rintro (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ |
      ⟨vs,names,tag,args,fields,i,rfl,rfl,h⟩ | ⟨vs,ts,rfl,rfl,h⟩ |
      ⟨e,Γ,Δ,x,body,a,b,rfl,rfl,h⟩ | ⟨e,fs,x,Γ,Δ,bs,rfl,h⟩ |
      ⟨k,a,rfl,rfl,h⟩ | ⟨k,rfl,rfl,h⟩ | ⟨k,a,rfl,rfl,h⟩ | ⟨vs,a,rfl,rfl,h⟩)
    · exact roll .int
    · exact roll .char
    · exact roll .str
    · exact roll .word8
    · exact roll .word64
    · exact roll .float64
    · exact roll (.con (names := names) (fields := fields) h)
    · exact roll (.tuple h)
    · exact roll (.closure (Γ := Γ) (Δ := Δ) h)
    · exact roll (.recclosure (Γ := Γ) (Δ := Δ) (bs := bs) h)
    · exact roll (.ref h)
    · exact roll (.bytes h)
    · exact roll (.array h)
    · exact roll (.vector h)"

private def proofs : List (String × String) := [
  ("v_nchotomy","intro x
  cases x <;> simp
  exact ⟨_,Iff.rfl⟩"),
  ("v_induction","rintro P ⟨l,c,f,r,a,b,e⟩
  exact valueInduct l c f r a b e"),
  ("tenv_abbrev_ok_def",compute), ("tenv_ctor_ok_def",compute), ("tenv_val_ok_def",compute),
  ("tenv_ok_def",compute), ("tenv_val_exp_ok_def",compute), ("type_ctor_def",compute),
  ("add_tenvE_def",compute), ("type_v_rules",rules), ("type_v_ind",induct),
  ("type_v_cases",invert), ("type_v_reference","exact propext refIff"),
  ("type_all_env_def",compute),
  ("type_all_env_reference","intro h
  obtain ⟨entry,he,ht⟩ := h.1.2.1.1 _ _ h.2.1
  have eq := Option.some.inj (he.symm.trans h.2.2)
  subst entry
  exact refIff.mp ht")] ++ Datatype.proofs ⟨"v","Value","valueCase",7⟩

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Source.checkedTable
  for x in [cakeValueTyping, cakeValue] do
    Statements.proveAll x T proofs

end Hol2Lean.CakeML.Source.Facts
