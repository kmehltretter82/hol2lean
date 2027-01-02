import Hol2Lean.CakeML.Calls
import Hol2Lean.CakeML.OpSound
import Hol2Lean.CakeML.ValueSubstitution

namespace Hol2Lean.CakeML.Ref
open Store

variable {g : TypeEnv} {d : Context} {c : Ctors} {m : StoreTypes} {env : Env} {s : State α}

theorem trans {m f j : StoreTypes} (a : storeTypeExtension m f) (b : storeTypeExtension f j) :
    storeTypeExtension m j := store_type_extension_trans Nat CellType _ _ _ ⟨a,b⟩

theorem refl (m : StoreTypes) : storeTypeExtension m m := store_type_extension_refl Nat CellType m

theorem consEval (e : Expr) (es : List Expr) (s : State α) (env : Env) :
    evaluate s env (e::es) =
    match evalOne e s env with
    | (s',.err err) => (s',.err err)
    | (s',.val v) =>
      match evaluate s' env es with
      | (s'',.err err) => (s'',.err err)
      | (s'',.val vs) => (s'',.val (v::vs)) := by
  simp only [evaluate,List.map_cons,sequence]
  rcases h : evalOne e s env with ⟨_,_ | _⟩ <;> rfl

/-- No function entry, partial operator, oracle update or exception along the
    evaluated syntax. Creating a closure is free. -/
def quiet : Expr → Prop
  | .app op es => (op = .alloc ∨ op = .read ∨ op = .write) ∧ ∀ e ∈ es, quiet e
  | .raise _ => False
  | .con _ es => ∀ e ∈ es, quiet e
  | .log _ a b => quiet a ∧ quiet b
  | .ifE a b e => quiet a ∧ quiet b ∧ quiet e
  | .letE _ e body => quiet e ∧ quiet body
  | .letrec _ body => quiet body
  -- A quiet body never raises, so its handler does not run.
  | .handle e _ | .typed e _ | .located e _ | .openE _ e | .assert e _ => quiet e
  | .mat .. => False
  | _ => True

/-- An exception, a timeout or a foreign call that does not return preserves
    all effects up to that point. All outcomes preserve both stamp counters.
    Quiet syntax changes only refs. -/
inductive Checked (c : Ctors) (m : StoreTypes) (s : State α) (q : Prop)
    (R : StoreTypes → A → Prop) (out : State α × Result A Val) : Prop where
  | success (f s' v) : storeTypeExtension m f → StoreOK c s'.refs f →
      s'.nextType = s.nextType → s'.nextExn = s.nextExn →
      out = (s',.val v) → R f v → (q → s' = {s with refs := s'.refs}) → Checked c m s q R out
  | raised (f s' v) : storeTypeExtension m f → StoreOK c s'.refs f →
      s'.nextType = s.nextType → s'.nextExn = s.nextExn →
      out = (s',.err (.raise v)) → Has 0 c f v Texn → ¬q → Checked c m s q R out
  | stopped (f s' a) : storeTypeExtension m f → StoreOK c s'.refs f →
      s'.nextType = s.nextType → s'.nextExn = s.nextExn → a ≠ .typeError →
      out = (s',.err (.abort a)) → ¬q → Checked c m s q R out

def Safe.{u} (k n : Nat) (c : Ctors) (g : TypeEnv) (d : Context) (e : Expr) (t : Ty) : Prop :=
  ∀ {α : Type u} (s : State α) (m : StoreTypes) (env : Env), s.clock ≤ k →
    StoreOK c s.refs m → Matches c m env g d →
    Checked c m s (quiet e) (fun f v => Has n c f v t) (evalOne e s env)

variable {k n : Nat}

theorem sequenceSound {α : Type u} {s : State α} {es ts} (args : listRel (Safe.{u} k n c g d) es ts)
    (le : s.clock ≤ k) (hs : StoreOK c s.refs m) (he : Matches c m env g d) :
    Checked c m s (∀ e ∈ es, quiet e) (fun f vs => listRel (Has n c f) vs ts) (evaluate s env es) := by
  induction es generalizing ts s m <;> cases ts <;> simp only [listRel] at args
  case cons.cons e es ih t ts =>
    rw [consEval]
    cases args.1 s m env le hs he
    case success f s' v ext typed nt ne run hv time =>
      have lt := (unfoldClock s e env).2
      rw [run] at lt ⊢
      cases ih (s := s') args.2 (Nat.le_trans lt le) typed (he.weaken ext)
      case success j s'' vs later out nt' ne' rest hvs remain =>
        exact .success j s'' (v::vs) (trans ext later) out (nt'.trans nt) (ne'.trans ne)
          (by simp only [rest]; rfl) ⟨keep later hv,hvs⟩ (fun q => by
            have h1 := remain (fun x hx => q x (.tail e hx))
            have h2 := time (q e (.head _))
            rw [h1,h2])
      case raised j s'' x later out nt' ne' rest hx nq =>
        exact .raised j s'' x (trans ext later) out (nt'.trans nt) (ne'.trans ne) (by simp only [rest]; rfl) hx
          (fun q => nq (fun x hx => q x (.tail e hx)))
      case stopped j s'' a later out nt' ne' fine rest nq =>
        exact .stopped j s'' a (trans ext later) out (nt'.trans nt) (ne'.trans ne) fine (by simp only [rest]; rfl)
          (fun q => nq (fun x hx => q x (.tail e hx)))
    case raised f s' x ext typed nt ne run hx nq =>
      exact .raised f s' x ext typed nt ne (by rw [run]; rfl) hx (fun q => nq (q e (.head _)))
    case stopped f s' a ext typed nt ne fine run nq =>
      exact .stopped f s' a ext typed nt ne fine (by rw [run]; rfl) (fun q => nq (q e (.head _)))
  case nil.nil => exact .success m s [] (refl m) hs rfl rfl rfl trivial (fun _ => rfl)

theorem Checked.chain {q p : Prop} {f} {s' : State α} {R : StoreTypes → A → Prop} {out}
    (h : Checked c f s' p R out) (ext : storeTypeExtension m f)
    (nt : s'.nextType = s.nextType) (ne : s'.nextExn = s.nextExn)
    (time : q → s' = {s with refs := s'.refs}) (implies : q → p) :
    Checked c m s q R out :=
  match h with
  | .success j s'' v later typed nt' ne' run hv eq =>
    .success j s'' v (trans ext later) typed (nt'.trans nt) (ne'.trans ne) run hv (fun a => by
      have h1 := eq (implies a)
      have h2 := time a
      rw [h1,h2])
  | .raised j s'' x later typed nt' ne' run hx no =>
    .raised j s'' x (trans ext later) typed (nt'.trans nt) (ne'.trans ne) run hx (fun a => no (implies a))
  | .stopped j s'' a later typed nt' ne' fine run no =>
    .stopped j s'' a (trans ext later) typed (nt'.trans nt) (ne'.trans ne) fine run (fun a => no (implies a))

/-- Run a checked computation, then continue from its result and store. -/
theorem Checked.andThen {q p r : Prop} {R : StoreTypes → A → Prop} {Q : StoreTypes → B → Prop}
    {out : State α × Result A Val} {next : State α → A → State α × Result B Val}
    (h : Checked c m s p R out) (less : out.1.clock ≤ s.clock) (first : q → p) (second : q → r)
    (tail : ∀ f (s' : State α) v, StoreOK c s'.refs f → storeTypeExtension m f → s'.clock ≤ s.clock → R f v →
      Checked c f s' r Q (next s' v)) :
    Checked c m s q Q (andThen out next) := by
  cases h
  case success f s' v ext typed nt ne run hv time =>
    subst run
    exact (tail f s' v typed ext less hv).chain ext nt ne (fun a => time (first a)) second
  case raised f s' v ext typed nt ne run hv no =>
    subst run
    exact .raised f s' v ext typed nt ne rfl hv (fun a => no (first a))
  case stopped f s' a ext typed nt ne fine run no =>
    subst run
    exact .stopped f s' a ext typed nt ne fine rfl (fun a => no (first a))

/-- Run a checked computation and handle the exception it may raise. -/
theorem Checked.rescue {q : Prop} {R : StoreTypes → A → Prop} {out : State α × Result A Val}
    {next : State α → Val → State α × Result A Val}
    (h : Checked c m s q R out) (less : out.1.clock ≤ s.clock)
    (tail : ∀ f (s' : State α) v, StoreOK c s'.refs f → storeTypeExtension m f → s'.clock ≤ s.clock →
      Has 0 c f v Texn → Checked c f s' False R (next s' v)) :
    Checked c m s q R (raiseOr out next) := by
  cases h
  case success f s' v ext typed nt ne run hv time =>
    subst run
    exact .success f s' v ext typed nt ne rfl hv time
  case raised f s' v ext typed nt ne run hv no =>
    subst run
    exact (tail f s' v typed ext less hv).chain ext nt ne (fun a => (no a).elim) no
  case stopped f s' a ext typed nt ne fine run no =>
    subst run
    exact .stopped f s' a ext typed nt ne fine rfl no

/-- Finish without touching the state. -/
theorem Checked.pure {q : Prop} {R : StoreTypes → A → Prop} {v} (hs : StoreOK c s.refs m) (hv : R m v) :
    Checked c m s q R (s,.val v) :=
  .success m s v (refl m) hs rfl rfl rfl hv (fun _ => rfl)

def SoundAt.{u} (c : Ctors) (k : Nat) :=
  ∀ ⦃g d e t⦄, Base g d → Typed g d e t → Safe.{u} k 0 c g d e t

theorem dispatchSound {α : Type u} {s : State α} {op t vs ts}
    (ok : good c) (ih : ∀ l < k, SoundAt.{u} c l) (le : s.clock ≤ k)
    (hs : StoreOK c s.refs m) (hop : typeOp op ts t) (free : checkFree 0 [] t)
    (args : listRel (Has 0 c m) vs.reverse ts) :
    Checked c m s (op = .alloc ∨ op = .read ∨ op = .write) (fun f v => Has 0 c f v t) (dispatch evalOne op s vs) := by
  unfold dispatch
  split
  · subst op
    obtain ⟨env,e,g,d,h,he,typed,run⟩ := opAppSound ok.1 hop args
    rw [run]
    dsimp only
    split
    · exact .stopped m s .timeout (refl m) hs rfl rfl nofun rfl (by simp)
    · have lt : (decClock s).clock < k := by simp [decClock]; omega
      have body := ih _ lt h typed (decClock s) m env (Nat.le_refl _) hs he
      exact Checked.chain (s := s) (s' := decClock s) body (refl m) rfl rfl (by simp) (by simp)
  split
  · subst op
    exact hop.elim
  split
  · subst op
    exact hop.elim
  split
  · subst op
    obtain ⟨a,rfl,rfl⟩ := hop
    rcases hrev : vs.reverse with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> rw [hrev] at args <;> simp [listRel] at args
    obtain ⟨b,hb⟩ := checkEqSound ok.1 v1 v2 a args.1 args.2
    exact .success m {s with ptrEq := skipAnswers 1 s.ptrEq} _ (refl m) hs rfl rfl (by simp only [hb]; rfl)
      (boolValTyped ok (b && s.ptrEq 0 0)) (by simp)
  · rename_i notCall _ _ notPtrEq
    obtain ⟨f,store,ffi,r,ext,typed,run,hr⟩ := opSound s.ffi ok hs notCall notPtrEq hop free args
    have local' (refOp : op = .alloc ∨ op = .read ∨ op = .write) : ffi = s.ffi ∧ ∃ v, r = .val v := by
      obtain ⟨_,_,v,_,_,run',_⟩ := primitive s.ffi ok.1 hs refOp hop free args
      cases Option.some.inj (run.symm.trans ((typedApp hop _ _).trans run'))
      exact ⟨rfl,v,rfl⟩
    unfold applyOp
    rw [run]
    rcases r with v | v | a
    · exact .success f {s with refs := store,ffi} v ext typed rfl rfl rfl hr
        (fun refOp => by rw [(local' refOp).1])
    · exact .raised f {s with refs := store,ffi} v ext typed rfl rfl rfl hr (fun refOp => nomatch (local' refOp).2)
    · refine .stopped f {s with refs := store,ffi} a ext typed rfl rfl ?_ rfl (fun refOp => nomatch (local' refOp).2)
      rintro rfl
      exact hr

end Hol2Lean.CakeML.Ref
