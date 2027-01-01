import Hol2Lean.CakeML.ReferenceEnv

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env}

variable {fs : Funs expressions.Expr} {bs : Bindings} {a b : Ty}

theorem functionNames (funcs : Functions expressions g d fs bs) :
    (fs.map Prod.fst).Nodup ∧ (∀ x, x ∈ fs.map Prod.fst ↔ ∃ t, Lib.lookup bs x = some t) := by
  induction funcs
  case nil => simp [Lib.lookup]
  case cons f _ _ _ fresh ih =>
    simp [ih.1,ih.2,fresh,Lib.lookup]
    intro x
    by_cases eq : f = x <;> simp [eq,Ne.symm]

theorem recursiveMatch (h : Base g d) (he : Matches c m env g d)
    (funcs : Functions expressions g (bindVars 0 bs d) fs bs) (nd : (fs.map Prod.fst).Nodup) :
    Matches c m {env with v := buildRecEnv fs env env.v} g (bindVars 0 bs d) := by
  suffices ∀ {part : Funs expressions.Expr} {bindings},
      Functions expressions g (bindVars 0 bs d) part bindings →
      (∀ x t, Lib.lookup bindings x = some t → Lib.lookup bs x = some t ∧ x ∈ fs.map Prod.fst) →
      Matches c m {env with v := part.foldr (fun p tail => nsBind p.1 (.recclosure env fs p.1) tail) env.v} g (bindVars 0 bindings d) by
    exact this funcs (fun x _ hx => ⟨hx,((functionNames funcs).2 x).mpr ⟨_,hx⟩⟩)
  intro part bindings typed
  induction typed
  case nil => exact fun _ => he
  case cons a b _ _ _ _ f _ _ _ fresh ih =>
    intro sub
    obtain ⟨eq,mem⟩ := sub f (Tfn a b) (by simp [Lib.lookup])
    have rest := ih (fun x t hx => sub x t (by
      have ne : f ≠ x := fun e => by subst x; simp [fresh] at hx
      simpa [Lib.lookup,ne] using hx))
    exact rest.opt (some f) (roll (.recclosure (Γ := g) (Δ := d) (bs := bs)
      ⟨h.globalOK,h.localOK,h.zero,he.1,he.2,funcs,eq,nd,mem⟩))

theorem opAppSound {vs ts} (ok : ctOK c) (hop : typeOp .call ts b)
    (args : listRel (Has 0 c m) vs ts) :
    ∃ env e g d, Base g d ∧ Matches c m env g d ∧ Typed g d e b ∧ doOpApp vs = some (env,e) := by
  obtain ⟨a,rfl⟩ := hop
  rcases vs with _ | ⟨fn,_|⟨v,_|_⟩⟩ <;> simp [listRel] at args
  cases unroll args.1
  case recclosure ρ group name Γ Δ bindings props =>
    obtain ⟨hg,hd,z,hc,hv,hfs,hname,nd,_⟩ := props
    have funcs : Functions expressions Γ (bindVars 0 bindings Δ) group bindings := hfs
    obtain ⟨x,body,found⟩ := funcs.find hname
    obtain ⟨typed,free⟩ := funcs.bodyTyped found hname
    simp only [numVars,z,Tfn,checkFree,List.forall_mem_cons] at free
    have base : Base Γ Δ := ⟨hg,hd,z⟩
    have ext := base.vars funcs (by simp [z])
    have renv := recursiveMatch base (env := ρ) (m := m) (c := c) ⟨hc,hv⟩ funcs nd
    refine ⟨_,body,Γ,_,ext.bind x free.1,renv.opt (some x) args.2,typed,?_⟩
    unfold findRec at found
    simp only [doOpApp]
    erw [ite_eq_left nd,searchEq,found]
    rfl
  case closure ρ Γ Δ x body props =>
    obtain ⟨hg,hd,z,hc,hv,free,typed⟩ := props
    have base : Base Γ Δ := ⟨hg,hd,z⟩
    have matched : Matches c m ρ Γ Δ := ⟨hc,hv⟩
    exact ⟨_,body,Γ,_,base.bind x free,matched.opt (some x) args.2,typed,rfl⟩
  case con => cases canonical (X := expressions) args.1 ok (by simp only [Tfn,Primitive]; decide)

end Hol2Lean.CakeML.Ref
