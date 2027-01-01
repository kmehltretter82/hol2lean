import Hol2Lean.CakeML.Environment

namespace Hol2Lean.CakeML.Environment.Facts
open Candle Candle.Faithful Store

private theorem imageUnion (f : A → B → Prop) (s : A → Prop) (x : B) :
    bigUnion (setImage f s) x ↔ ∃ p, s p ∧ f p x := by
  constructor
  · rintro ⟨_,hx,p,rfl,hp⟩
    exact ⟨p,hp,hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨_,hx,p,rfl,hp⟩

private theorem members {M N V : Type _} (xs : List (N × V)) (ms : List (M × NS M N V)) :
    nsValues (.bind xs ms) =
      Lib.union (bigUnion (setImage setSnd (Lib.listSet xs)))
        (bigUnion (setImage nsValues (bigUnion (setImage setSnd (Lib.listSet ms))))) := by
  funext x
  rw [nsValues, Lib.union, imageUnion, imageUnion]
  apply propext
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_, (imageUnion ..).mpr ⟨p.val,p.property,rfl⟩,hp⟩
  · rintro ⟨ns,h,hns⟩
    obtain ⟨p,hp,e⟩ := (imageUnion ..).mp h
    exact ⟨⟨p,hp⟩, (show ns = p.2 from e) ▸ hns⟩

private def compute := "repeat' first | rfl | apply And.intro | intro"

private def datatypes : List Datatype := [
  ⟨"id","Ident","idCase",2⟩, ⟨"namespace","NS","nsCase",1⟩,
  ⟨"lit","Literal","litCase",6⟩, ⟨"tenv_val_exp","Context","contextCase",3⟩,
  ⟨"type_env","TypeEnv","typeEnvCase",1⟩, ⟨"sem_env","SemEnv","semCase",1⟩]

private def proofs : List (String × String) := [
  ("bind_tvar_def","simp [All, bindTvar, cond]"),
  ("id_11","simp [All, short]"), ("id_distinct","simp [All, short]"),
  ("id_nchotomy","intro x
  cases x <;> simp [short]"), ("id_case_def","simp [All, short, idCase]"),
  ("id_induction","intro P h x
  induction x <;> simp_all [All, Imp, short]"),
  ("namespace_11","simp [All, CakeML.bind]"),
  ("namespace_nchotomy","intro x
  cases x <;> simp [CakeML.bind]"),
  ("namespace_case_def",compute),
  ("namespace_induction","exact fun P h => nsInduct fun ms ih => h ms fun t p hp =>
    (show t = p.2 from hp.1).symm ▸ ih p hp.2"),
  ("namespace_namespaceSET3_thm","exact members _ _")] ++
  (["finite_map_FUPDATE_LIST_THM", "alist_ALOOKUP_def", "list_LIST_REL_def",
    "nsLookup_def","nsLookupMod_def","nsSub_def","nsAll2_def","nsAll_def","nsEmpty_def",
    "nsBind_def","nsAppend_def","nsLift_def","alist_to_ns_def","nsBindList_def","nsOptBind_def",
    "nsSing_def","mk_id_def","id_to_n_def","id_to_mods_def","bind_var_list_def",
    "num_tvs_def","recordtype_type_env_seldef_v_def","recordtype_type_env_seldef_c_def",
    "recordtype_type_env_seldef_t_def","recordtype_sem_env_seldef_v_def","recordtype_sem_env_seldef_c_def",
    "pair_setSND_def","pred_set_IN_UNION","pred_set_IN_IMAGE","pred_set_IN_BIGUNION",
    "semanticPrimitives_sem_envSET_thm"].map fun n => (n,compute)) ++
  datatypes.flatMap Datatype.proofs ++ Lib.proofs

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept Environment.checkedTable
  for x in [valueLibrary, cakeNamespace, cakeLiteral, cakeTypeEnv, cakeSemEnv, environmentSets] do
    Statements.proveAll x T proofs

private def requirements : List Alignment.Rule := [
  Mappings.constructors "id" ["HOL4.namespace.Short","HOL4.namespace.Long"],
  Mappings.constructors "namespace" ["HOL4.namespace.Bind"],
  Mappings.constructors "lit" (["IntLit","Char","StrLit","Word8","Word64","Float64"].map ("HOL4.ast." ++ ·)),
  Mappings.constructors "tenv_val_exp" (["Empty","Bind_tvar","Bind_name"].map ("HOL4.typeSystem." ++ ·)),
  Mappings.constructors "type_env" ["HOL4.typeSystem.recordtype\\.type_env"],
  Mappings.constructors "sem_env" ["HOL4.semanticPrimitives.recordtype\\.sem_env"],
  .specification "HOL4.finite_map.FUPDATE_LIST" ["finite_map_FUPDATE_LIST_THM"],
  .specification "HOL4.pred_set.UNION" ["pred_set_IN_UNION"],
  .specification "HOL4.pred_set.IMAGE" ["pred_set_IN_IMAGE"],
  .specification "HOL4.pred_set.BIGUNION" ["pred_set_IN_BIGUNION"],
  .specification "HOL4.namespace.namespaceSET3" ["namespace_namespaceSET3_thm"],
  .specification "HOL4.semanticPrimitives.sem_envSET" ["semanticPrimitives_sem_envSET_thm"]]

open Lean in
run_cmd do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept Environment.checkedTable)
    (Environment.articles.map fun (name,x) => ⟨name,x,`Hol2Lean.CakeML.Environment.Facts,[]⟩)
    requirements [provider, ← ofExcept Store.checkedTable, ← ofExcept Operations.checkedTable]

end Hol2Lean.CakeML.Environment.Facts
