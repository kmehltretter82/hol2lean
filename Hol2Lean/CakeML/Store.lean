import Hol2Lean.Candle.Faithful.Statement

/- The store laws in typeSound are polymorphic in both keys and values.
   Reuse the extensional finite maps already certified for holSyntax. -/
namespace Hol2Lean.CakeML.Store
open Candle Candle.Faithful
export Lib (optionCase)

/-- Left-biased union is finite. Induction constructs the result by inserting
    the left map's bindings into the right map. -/
private theorem unionExists (l r : FMap α β) :
    ∃ m : FMap α β, ∀ k, flookup m k = optionCase (flookup l k) (flookup r k) some :=
  fmap_induct (P := fun f => ∃ m : FMap α β, ∀ k,
      flookup m k = optionCase (flookup f k) (flookup r k) some)
    ⟨r, fun k => by rw [flookup_empty]; rfl⟩
    (fun f ⟨m, h⟩ x y _ => ⟨fupdate m (x,y), fun k => by
      rw [flookup_update, flookup_update, h]
      split <;> rfl⟩) l

noncomputable def funion (l r : FMap α β) := (unionExists l r).choose

theorem lookupUnion (l r : FMap α β) (k : α) :
    flookup (funion l r) k = optionCase (flookup l k) (flookup r k) some :=
  (unionExists l r).choose_spec k

def submap (small large : FMap α β) : Prop :=
  ∀ k v, flookup small k = some v → flookup large k = some v

def weakS (large small : FMap α β) : Prop := submap small large

def storeTypeExtension (old new : FMap α β) : Prop :=
  ∃ extra, new = funion extra old ∧ ∀ k, flookup extra k = none ∨ flookup old k = none

def library : Statements.Export where
  article := include_str "../../experiments/statements/storeLibrary.art"
  names := include_str "../../experiments/statements/storeLibrary.names"
  schemes := include_str "../../experiments/statements/storeLibrary.tsv"

def initial : Statements.Export where
  article := include_str "../../experiments/statements/storeExtension.art"
  names := include_str "../../experiments/statements/storeExtension.names"
  schemes := include_str "../../experiments/statements/storeExtension.tsv"

def symbols := Statements.symbols [library, initial]
  (Candle.Faithful.operators.filter fun (n,_) =>
    n == "HOL4.finite_map.fmap" || n == "HOL4.option.option")
  (Candle.Faithful.symbols ++ [
    ("HOL4.finite_map.FUNION", "funion"), ("HOL4.finite_map.SUBMAP", "submap"),
    ("HOL4.weakening.weakS", "weakS"), ("HOL4.typeSound.store_type_extension", "storeTypeExtension")])

def checkedTable := symbols.table `Hol2Lean.CakeML.Store.Table

namespace Table
set_option linter.all false in
run_cmd Statements.defineTable symbols
end Table

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  Statements.proveAll library T [
    ("option_option_case_def", "exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩"),
    ("finite_map_FLOOKUP_FUNION", "exact lookupUnion _ _ _"),
    ("finite_map_SUBMAP_FLOOKUP_EQN", "rfl"),
    ("weakening_weakS_def", "exact fun _ _ => rfl")]

theorem extensionRefl (s : FMap α β) : storeTypeExtension s s :=
  ⟨fempty, fmap_ext (funext fun k => by simp [lookupUnion, flookup_empty, optionCase]),
    fun k => .inl (flookup_empty k)⟩

theorem extensionTrans {s t u : FMap α β} (st : storeTypeExtension s t)
    (tu : storeTypeExtension t u) : storeTypeExtension s u := by
  obtain ⟨a, rfl, ha⟩ := st
  obtain ⟨b, rfl, hb⟩ := tu
  -- The second batch takes precedence, just as in the two successive unions.
  refine ⟨funion b a, fmap_ext (funext fun k => ?_), fun k => ?_⟩
  · simp only [lookupUnion]
    cases flookup b k <;> rfl
  · exact (ha k).elim (fun h => (hb k).imp
      (fun e => by simp [lookupUnion, e, h, optionCase])
      (fun e => by simpa [lookupUnion, h, optionCase] using e)) Or.inr

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  Statements.proveAll initial (← ofExcept checkedTable) [
    ("store_type_extension_def", "exact fun _ _ => rfl"),
    ("store_type_extension_refl", "exact extensionRefl"),
    ("store_type_extension_trans", "exact fun _ _ _ h => extensionTrans h.1 h.2")]

open Lean in
/-- The initial articles supply all mapping laws. Extra articles use the same table. -/
def audit (extra : List Alignment.Article) : Elab.Command.CommandElabM Unit := do
  let provider ← ofExcept (Candle.Faithful.table.table `Hol2Lean.Candle.Faithful.Table)
  Alignment.audit (← ofExcept checkedTable) ([
    ⟨"storeLibrary", library, `Hol2Lean.CakeML.Store, []⟩,
    ⟨"storeExtension", initial, `Hol2Lean.CakeML.Store, []⟩] ++ extra) [
    .specification "HOL4.finite_map.FUNION" ["finite_map_FLOOKUP_FUNION"],
    .equation "HOL4.finite_map.SUBMAP" "finite_map_SUBMAP_FLOOKUP_EQN",
    .equation "HOL4.option.option_CASE" "option_option_case_def",
    .equation "HOL4.weakening.weakS" "weakening_weakS_def",
    .equation "HOL4.typeSound.store_type_extension" "store_type_extension_def"] [provider]

end Hol2Lean.CakeML.Store
