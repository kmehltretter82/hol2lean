import Hol2Lean.CakeML.Values

namespace Hol2Lean.CakeML

/-- The HOL4 induction principle follows all captured values through the
    nested module tree, including entries shadowed by earlier bindings. -/
theorem valueInduct {E : Type} {P : Value E → Prop}
    (lit : ∀ l, P (.lit l))
    (con : ∀ vs, (∀ v ∈ vs, P v) → ∀ tag, P (.con tag vs))
    (closure : ∀ env, (∀ v, semSet env v → P v) → ∀ body x, P (.closure env x body))
    (reccl : ∀ env, (∀ v, semSet env v → P v) → ∀ x fs, P (.recclosure env fs x))
    (loc : ∀ b k, P (.loc b k))
    (vec : ∀ vs, (∀ v ∈ vs, P v) → P (.vector vs))
    (env : ∀ e, (∀ v, semSet e v → P v) → ∀ i, P (.env e i)) : ∀ v, P v :=
  Value.rec (motive_1 := P)
    (motive_2 := fun vs => ∀ v ∈ vs, P v)
    (motive_3 := fun e => ∀ v, semSet e v → P v)
    (motive_4 := fun ns => ∀ v, nsValues ns v → P v)
    (motive_5 := fun xs => ∀ p ∈ xs, P p.2)
    (motive_6 := fun ms => ∀ p ∈ ms, ∀ v, nsValues p.2 v → P v)
    (motive_7 := fun p => P p.2)
    (motive_8 := fun p => ∀ v, nsValues p.2 v → P v)
    lit (fun tag vs ih => con vs ih tag) (fun e x b ih => closure e ih b x)
    (fun e fs x ih => reccl e ih x fs) loc vec (fun e i ih => env e ih i)
    nofun (fun _ _ hp ih _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (ih _))
    (fun _ _ ih => ih)
    (fun xs ms hv hm v h => by
      rw [nsValues] at h
      rcases h with ⟨p,hp,rfl⟩ | ⟨p,hp⟩
      · exact hv p hp
      · exact hm p.val p.property _ hp)
    nofun (fun _ _ hp ih _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (ih _))
    nofun (fun _ _ hp ih _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (ih _))
    (fun _ _ hp => hp) (fun _ _ hp => hp)

end Hol2Lean.CakeML
