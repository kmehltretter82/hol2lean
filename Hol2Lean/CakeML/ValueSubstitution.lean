import Hol2Lean.CakeML.Instantiation

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env}

open Candle Candle.Faithful Classical

variable {args : List Ty} {n k : Nat} {t : Ty}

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
    exact subSpecialize names ts (ok.1 _ _ entry) ▸ subRel len ok free rel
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
