import Hol2Lean.CakeML.Instantiation

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env}

open Candle Candle.Faithful Classical

variable {args : List Ty} {n k : Nat} {t : Ty}

private noncomputable def envOf (xs : List MLString) (ts : List Ty) :=
  fupdateList fempty (xs.zip ts).reverse

private theorem envMap (xs : List MLString) (ts : List Ty) (x : MLString) :
    flookup (envOf xs (ts.map (sub args))) x =
      (flookup (envOf xs ts) x).map (sub args) := by
  induction xs generalizing ts <;> cases ts <;>
    simp [envOf,fupdateList,flookup_empty,flookup_update]
  case cons.cons y ys ih a ts => split <;> first | rfl | simpa [envOf,fupdateList] using ih ts

private theorem subField (xs : List MLString) (ts : List Ty) :
    ∀ t, checkFree 0 xs t → sub args (substType (envOf xs ts) t) =
      substType (envOf xs (ts.map (sub args))) t :=
  tyInduct (P := fun t => checkFree 0 xs t → sub args (substType (envOf xs ts) t) =
      substType (envOf xs (ts.map (sub args))) t)
    (fun x _ => by
      rw [substType,substType,envMap]
      cases flookup (envOf xs ts) x <;> simp [optionCase,sub,instantiate])
    (fun _ => by simp [checkFree])
    (fun ts ih i h => by
      simp only [substType,subApp,List.map_map]
      rw [checkFree] at h
      exact congrArg (fun l => Ty.app l i) (List.map_congr_left (fun x hx => ih x hx (h x hx))))

def Retype : Related staticModel.Expr := fun k c m v t =>
  Has k c m v t ∧ ∀ {n : Nat} {args : List Ty}, k = args.length → ctOK c →
    (∀ a ∈ args, checkFree n [] a) → Has n c m v (sub args t)

theorem subRel {vs ts} (len : k = args.length) (ok : ctOK c)
    (free : ∀ a ∈ args, checkFree n [] a) (h : listRel (Retype k c m) vs ts) :
    listRel (Has n c m) vs (ts.map (sub args)) := by
  induction vs generalizing ts <;> cases ts <;> simp only [listRel,List.map_cons,List.map_nil] at *
  case cons.cons ih _ _ => exact ⟨h.1.2 len ok free,ih h.2⟩

theorem retypeRule {v : Value staticModel.Expr} (step : Rule staticModel Retype k c m v t)
    (len : k = args.length) (ok : ctOK c) (free : ∀ a ∈ args, checkFree n [] a) :
    Has n c m v (sub args t) := by
  cases step
  case recclosure ρ fs x Γ Δ bs h =>
    obtain ⟨hg,hd,z,hc,hv,funcs,entry,nd,mem⟩ := h
    subst k
    have w := substitution (g := Γ) (d := Δ) ⟨hg,hd,z⟩ free
    have mapped := (typedFunsIff.mpr funcs).substitute (w.vars bs)
    exact roll (.recclosure (Γ := Γ) (Δ := Δ) (bs := subBindings args bs)
      ⟨hg,hd,z,hc,nsAll2Mono hv (fun _ _ _ a => a.1),mapped.functions,
        by simp [lookupBindings,entry],nd,mem⟩)
  case closure ρ Γ Δ x body a b h =>
    obtain ⟨hg,hd,z,hc,hv,fa,typed⟩ := h
    subst k
    rw [subFn]
    have w := substitution (g := Γ) (d := Δ) ⟨hg,hd,z⟩ free
    exact roll (.closure (Γ := Γ) (Δ := Δ) ⟨hg,hd,z,hc,nsAll2Mono hv (fun _ _ _ p => p.1),
      subFree free a fa,Typed.substitute typed (w.name x a)⟩)
  case con vs names ts fields tag i h =>
    obtain ⟨valid,size,rel,entry⟩ := h
    rw [subApp]
    refine roll (.con ⟨List.forall_mem_map.mpr (fun x hx => subFree free _ (len ▸ valid x hx)),
      size.trans (List.length_map _).symm,?_,entry⟩)
    have eq : (specialize names ts fields).map (sub args) =
        specialize names (ts.map (sub args)) fields := by
      rw [specialize,specialize,List.map_map]
      exact List.map_congr_left (fun x hx => subField names ts x (ok.1 _ _ entry x hx))
    exact eq ▸ subRel len ok free rel
  case tuple rel => simpa only [Ttup,subApp] using roll (S := staticModel) (.tuple (subRel len ok free rel))
  case ref h => simpa [Tref,subApp,subClosed _ h.1] using roll (S := staticModel) (n := n) (c := c) (.ref h)
  case array h => simpa [Tarray,subApp,subClosed _ h.1] using roll (S := staticModel) (n := n) (c := c) (.array h)
  case vector h =>
    simp [Tvector,subApp,subClosed _ h.1]
    exact roll (.vector ⟨h.1,fun v hv => by simpa [subClosed _ h.1] using (h.2 v hv).2 len ok free⟩)
  all_goals simp only [Tint,Tchar,Tstring,Tword8,Tword64,Tdouble,Tword8array,subApp,List.map_nil]
  all_goals apply roll; constructor <;> assumption

/-- Simultaneous instantiation of a value scheme. Captured values retain
    their own schemes. The constructor case uses the field invariant in ctOK. -/
theorem valueSubst {v : Value staticModel.Expr} (h : Has k c m v t)
    (len : k = args.length) (ok : ctOK c) (free : ∀ a ∈ args, checkFree n [] a) :
    Has n c m v (sub args t) :=
  (h Retype (fun _ _ _ _ _ step =>
    ⟨roll (step.mono fun _ _ _ _ _ p => p.1),fun {_ _} => retypeRule step⟩)).2 len ok free

end Hol2Lean.CakeML.Ref
