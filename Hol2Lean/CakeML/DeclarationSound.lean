import Hol2Lean.CakeML.DatatypeSound
import Hol2Lean.CakeML.CheckSound

/- Well-typed declarations never cause a type error. -/
namespace Hol2Lean.CakeML.Ref
open Candle (MLString FMap alistToFmap)
open Candle.Faithful Store Source.Facts

variable {c : Ctors} {m f : StoreTypes} {is js : Nat → Prop} {env : Env} {g o : TypeEnv}

/-- The values bound by a pattern as an environment of polymorphic values. -/
theorem boundEnv {n} : ∀ {b : Binds Val} {bs : Bindings}, Bound n c f b bs →
    typeEnv Has c f ⟨fromList b,nsEmpty⟩ ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩ := by
  intro b bs h
  refine ⟨relEmpty,relList (q := fun v (p : Nat × Ty) => Has p.1 c f v p.2) ?_⟩
  unfold addTvs Bound at *
  induction b generalizing bs with
  | nil => cases bs <;> first | trivial | cases h
  | cons x b ih =>
    cases bs with
    | nil => cases h
    | cons y bs => exact ⟨h.1,ih h.2⟩

theorem letSound {α : Type u} {s : State α} {l p e t bs n} (inv : Invariant s env c m is g)
    (value : n ≠ 0 → isValue e) (nd : (patNames p).Nodup) (hp : TypedPat n g p t bs)
    (he : Typed g (bindTvar n .empty) e t) :
    DecOK is c m env g ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩ (runDec evalOne (.letD l p e) s env) := by
  have base : Base g .empty := ⟨inv.types,trivial,rfl⟩
  have safe : Safe.{u} s.clock n c g .empty e t :=
    if z : n = 0 then by subst n; exact soundAt inv.ctors _ base he
    else safeValue inv.ctors.1 base he (value z)
  simp only [runDec]
  rw [ite_eq_left ⟨nd,he.ctors inv.values.1⟩]
  cases safe s m env (Nat.le_refl _) inv.store inv.values with
  | success f t v ext store nt ne out hv _ =>
    have next := (inv.step ext store nt ne).fewer (js := Lib.empty) nofun
    rw [out]
    simp only [andThen]
    rcases hp.sound inv.ctors.1 inv.values.1 store hv (b := []) (tb := []) trivial with miss | ⟨b,hit,hb⟩
    · rw [miss]
      exact .raised c f (.onlyStore ext) (bindException inv.ctors) next
    · rw [hit]
      have typed := boundEnv (List.append_nil bs ▸ hb)
      exact .bound c f (.onlyStore ext) typed (next.extend (okTvs (hp.free inv.types.2.2).2) typed)
  | raised f t v ext store nt ne out hv =>
    rw [out]
    exact .raised c f (.onlyStore ext) hv ((inv.step ext store nt ne).fewer nofun)
  | stopped f t a ext store nt ne bad out =>
    rw [out]
    exact .stopped c f (.onlyStore ext) bad

theorem recSound {α : Type u} {s : State α} {l fs bs n} (inv : Invariant s env c m is g)
    (typed : TypedFuns g (bindVars 0 bs (bindTvar n .empty)) fs bs) :
    DecOK is c m env g ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩ (runDec evalOne (.letrecD l fs) s env) := by
  have names := functionNames typed.functions
  simp only [runDec]
  rw [ite_eq_left ⟨names.1,typed.ctors inv.values.1⟩]
  have closure : ∀ x t, Lib.lookup bs x = some t → Has n c m (.recclosure env fs x) t := fun x t found =>
    roll (.recclosure (Γ := g) (Δ := .empty) (bs := bs) ⟨inv.types,trivial,rfl,inv.values.1,inv.values.2,
      typed.functions,found,names.1,(names.2 x).mpr ⟨t,found⟩⟩)
  have part : ∀ {fs' bs'}, Functions expressions g (bindVars 0 bs (bindTvar n .empty)) fs' bs' →
      (∀ x t, Lib.lookup bs' x = some t → Has n c m (.recclosure env fs x) t) →
      nsAll2 (fun (_ : Name) v (p : Nat × Ty) => Has p.1 c m v p.2)
        (fs'.foldr (fun p (tail : Names Val) => nsBind p.1 (.recclosure env fs p.1) tail) nsEmpty)
        (fromList (addTvs n bs')) := by
    intro fs' bs' h
    induction h with
    | nil => exact fun _ => relEmpty
    | @cons _ _ _ _ _ _ f _ _ _ fresh ih =>
      intro each
      refine relBind (ih fun x t found => each x t ?_) (each _ _ (by simp [Lib.lookup]))
      have ne : f ≠ x := fun e => by subst e; cases fresh.symm.trans found
      simpa [Lib.lookup,ne] using found
  have env' : typeEnv Has c m ⟨buildRecEnv fs env nsEmpty,nsEmpty⟩ ⟨fromList (addTvs n bs),nsEmpty,nsEmpty⟩ :=
    ⟨relEmpty,part typed.functions closure⟩
  have ok := okTvs (n := n) (bs := bs) fun b mem => by simpa only [countVars] using funsFree typed b mem
  exact .bound c m (.refl c m) env' ((inv.fewer nofun).extend ok env')

section
variable {α : Type u} {s : State α}

theorem DecOK.mono {out : State α × Result Env Val} (h : DecOK is c m env g o out) (sub : ∀ i, is i → js i) :
    DecOK js c m env g o out :=
  match h with
  | .bound d f grown typed inv => .bound d f (grown.mono sub) typed inv
  | .raised d f grown typed inv => .raised d f (grown.mono sub) typed inv
  | .stopped d f grown ok => .stopped d f (grown.mono sub) ok

/-- Run the next declarations in the environment left by the first ones.
    `join` combines what the two of them bind. -/
theorem DecOK.next {u w : TypeEnv} {out : State α × Result Env Val} {cont : State α → Env → State α × Result Env Val}
    {join : Env → Env → Env} (h : DecOK is c m env g o out) (inv : Invariant s env c m (Lib.union is js) g)
    (apart : disjoint is js)
    (rest : ∀ {t first d f}, Invariant t (extendEnv first env) d f js (extendTypes o g) →
      DecOK js d f (extendEnv first env) (extendTypes o g) u (cont t first))
    (joined : ∀ {d f first last} {t : State α}, typeEnv Has d f env g → typeEnv Has d f first o → typeEnv Has d f last u →
      Invariant t (extendEnv last (extendEnv first env)) d f Lib.empty (extendTypes u (extendTypes o g)) →
      typeEnv Has d f (join last first) w ∧ Invariant t (extendEnv (join last first) env) d f Lib.empty (extendTypes w g)) :
    DecOK (Lib.union is js) c m env g w
      (andThen out fun t first => andThen (cont t first) fun t last => (t,.val (join last first))) := by
  cases h with
  | @bound t first d f grown typed inv' =>
    have second : DecOK js d f (extendEnv first env) (extendTypes o g) u (cont t first) :=
      rest (inv'.reserve inv grown apart)
    simp only [andThen]
    generalize cont t first = out' at second ⊢
    cases second with
    | bound d' f' grown' typed' inv'' =>
      have old := weakenEnv inv.values (grown.trans grown').ctors (grown.trans grown').store
      obtain ⟨typed,ok⟩ := joined old (weakenEnv typed grown'.ctors grown'.store) typed' inv''
      exact .bound d' f' (grown.trans grown') typed ok
    | raised d' f' grown' typed' inv'' =>
      exact .raised d' f' (grown.trans grown') typed' (inv''.restore inv (grown.trans grown'))
    | stopped d' f' grown' ok => exact .stopped d' f' (grown.trans grown') ok
  | raised d f grown typed inv' => exact .raised d f (grown.mono fun _ => .inl) typed inv'
  | stopped d f grown ok => exact .stopped d f (grown.mono fun _ => .inl) ok
end

private theorem finish (out : State α × Result A Val) : andThen out (fun t v => (t,.val v)) = out := by
  obtain ⟨t,v | e⟩ := out <;> rfl

mutual
  theorem TypedDec.sound {α : Type u} {x g d is o c m env} {s : State α} (h : TypedDec x g d is o)
      (inv : Invariant s env c m is g) : DecOK is c m env g o (runDec evalOne d s env) :=
    match h with
    | .poly value nd p e _ => letSound inv (fun _ => value) nd p e
    | .mono _ nd p e => letSound (n := 0) inv (fun no => (no rfl).elim) nd p e
    | .letrecD fs _ => recSound inv fs
    | .typeD nd free typed len => typesSound inv nd free typed len
    | .abbrevD free names _ => by
      simp only [runDec]
      exact .bound c m (.refl c m) ⟨relEmpty,relEmpty⟩ ((inv.fewer nofun).extend
        ⟨allEmpty,allEmpty,allSing (astScoped inv.types.2.2 _ free names)⟩ ⟨relEmpty,relEmpty⟩)
    | .exnD free names => exnSound inv free names
    | .openD (path := path) entry => by
      simp only [runDec]
      obtain ⟨ev,ec,_⟩ := openParts entry
      obtain ⟨cs,hc,cc⟩ := nsAll2.opened (q := typeCtor c ()) inv.values.1 ec
      obtain ⟨vs,hv,vv⟩ := nsAll2.opened (q := fun v (p : Nat × Ty) => Has p.1 c m v p.2) inv.values.2 ev
      have found : openEnv path env = some ⟨vs,cs⟩ := by
        simp only [openEnv,openModuleEq,hc,Option.map_some]
        erw [hv]
        rfl
      rw [found]
      exact .bound c m (.refl c m) ⟨cc,vv⟩ ((inv.fewer nofun).extend (okOpen inv.types entry) ⟨cc,vv⟩)
    | .modD (m := k) ds => by
      simp only [runDec]
      have body := TypedDecs.sound ds inv
      have ok := okLift (ds.ok inv.types)
      generalize runDecs _ _ _ _ = out at body
      cases body with
      | bound d f grown typed inv' =>
        have typed := liftEnv typed k
        exact .bound d f grown typed ⟨okExtend inv.types (ok k),inv'.ctors,inv'.stamps,
          appendEnv typed (weakenEnv inv.values grown.ctors grown.store),inv'.store⟩
      | raised d f grown typed inv' => exact .raised d f grown typed inv'
      | stopped d f grown ok => exact .stopped d f grown ok
    | .localD inner outer apart => by
      simp only [runDec]
      have okOuter := outer.ok (okExtend inv.types (inner.ok inv.types))
      have both := (inner.sound (inv.fewer fun _ => .inl)).next (join := fun last _ => last) inv apart
        (fun inv' => outer.sound inv') fun old _ typed inv' =>
          ⟨typed,okExtend inv.types okOuter,inv'.ctors,inv'.stamps,appendEnv typed old,inv'.store⟩
      simpa only [finish] using both
  theorem TypedDecs.sound {α : Type u} {x g ds is o c m env} {s : State α} (h : TypedDecs x g ds is o)
      (inv : Invariant s env c m is g) : DecOK is c m env g o (runDecs evalOne ds s env) :=
    match h with
    | .nil => by
      simp only [runDecs]
      exact .bound c m (.refl c m) emptyEnv (inv.extend okEmpty emptyEnv)
    | .cons d ds apart => by
      simp only [runDecs]
      exact (d.sound (inv.fewer fun _ => .inl)).next (join := extendEnv) inv apart (fun inv' => ds.sound inv')
        fun {_ _ first last _} _ typed typed' inv' => ⟨appendEnv typed' typed,by
          rw [extendTypesAssoc]
          exact (extendEnvAssoc last first env).symm ▸ inv'⟩
end

end Hol2Lean.CakeML.Ref
