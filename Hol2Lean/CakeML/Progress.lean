import Hol2Lean.CakeML.Calls
import Hol2Lean.CakeML.ShapeSound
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

/-- No function entry or exception along the evaluated syntax.
    Creating a closure is free. -/
def quiet : Expr → Prop
  | .app op es => op ≠ .call ∧ ∀ e ∈ es, quiet e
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

/-- A timeout or an exception preserves all effects up to that point. All
    outcomes preserve stamps and the FFI. Quiet syntax returns at full clock. -/
inductive Checked (c : Ctors) (m : StoreTypes) (s : State α) (q : Prop)
    (R : StoreTypes → A → Prop) (out : State α × Result A Val) : Prop where
  | success (f refs k v) : storeTypeExtension m f → StoreOK c refs f →
      out = ({s with refs,clock := k},.val v) → R f v → (q → k = s.clock) → Checked c m s q R out
  | raised (f refs k v) : storeTypeExtension m f → StoreOK c refs f →
      out = ({s with refs,clock := k},.err (.raise v)) → Has 0 c f v Texn → ¬q → Checked c m s q R out
  | timeout (f refs) : storeTypeExtension m f → StoreOK c refs f →
      out = ({s with refs,clock := 0},.err (.abort .timeout)) → ¬q → Checked c m s q R out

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
    case success f refs ticks v ext typed run hv time =>
      have lt := (unfoldClock s e env).2
      rw [run] at lt ⊢
      cases ih (s := {s with refs,clock := ticks}) args.2 (Nat.le_trans lt le) typed (he.weaken ext)
      case success j rs last vs later out rest hvs remain =>
        exact .success j rs last (v::vs) (trans ext later) out (by simp only [rest]; rfl)
          ⟨keep later hv,hvs⟩ (fun q => (remain (fun x hx => q x (.tail e hx))).trans (time (q e (.head _))))
      case raised j rs last x later out rest hx nq =>
        exact .raised j rs last x (trans ext later) out (by simp only [rest]; rfl) hx
          (fun q => nq (fun x hx => q x (.tail e hx)))
      case timeout j rs later out rest nq =>
        exact .timeout j rs (trans ext later) out (by simp only [rest]; rfl) (fun q => nq (fun x hx => q x (.tail e hx)))
    case raised f refs ticks x ext typed run hx nq =>
      exact .raised f refs ticks x ext typed (by rw [run]; rfl) hx (fun q => nq (q e (.head _)))
    case timeout f refs ext typed run nq =>
      exact .timeout f refs ext typed (by rw [run]; rfl) (fun q => nq (q e (.head _)))
  case nil.nil => exact .success m s.refs s.clock [] (refl m) hs rfl trivial (fun _ => rfl)

theorem Checked.chain {q p : Prop} {f refs ticks} {R : StoreTypes → A → Prop} {out}
    (h : Checked c f {s with refs,clock := ticks} p R out)
    (ext : storeTypeExtension m f) (time : q → ticks = s.clock) (implies : q → p) :
    Checked c m s q R out :=
  match h with
  | .success j rs k v later typed run hv eq =>
    .success j rs k v (trans ext later) typed run hv (fun a => (eq (implies a)).trans (time a))
  | .raised j rs k x later typed run hx no =>
    .raised j rs k x (trans ext later) typed run hx (fun a => no (implies a))
  | .timeout j rs later typed run no =>
    .timeout j rs (trans ext later) typed run (fun a => no (implies a))

/-- Run a checked computation, then continue from its result and store. -/
theorem Checked.andThen {q p r : Prop} {R : StoreTypes → A → Prop} {Q : StoreTypes → B → Prop}
    {out : State α × Result A Val} {next : State α → A → State α × Result B Val}
    (h : Checked c m s p R out) (less : out.1.clock ≤ s.clock) (first : q → p) (second : q → r)
    (tail : ∀ f (refs : Memory Val) k v, StoreOK c refs f → storeTypeExtension m f → k ≤ s.clock → R f v →
      Checked c f {s with refs,clock := k} r Q (next {s with refs,clock := k} v)) :
    Checked c m s q Q (andThen out next) := by
  cases h
  case success f refs k v ext typed run hv time =>
    subst run
    exact (tail f refs k v typed ext less hv).chain ext (fun a => time (first a)) second
  case raised f refs k v ext typed run hv no =>
    subst run
    exact .raised f refs k v ext typed rfl hv (fun a => no (first a))
  case timeout f refs ext typed run no =>
    subst run
    exact .timeout f refs ext typed rfl (fun a => no (first a))

/-- Run a checked computation and handle the exception it may raise. -/
theorem Checked.rescue {q : Prop} {R : StoreTypes → A → Prop} {out : State α × Result A Val}
    {next : State α → Val → State α × Result A Val}
    (h : Checked c m s q R out) (less : out.1.clock ≤ s.clock)
    (tail : ∀ f (refs : Memory Val) k v, StoreOK c refs f → storeTypeExtension m f → k ≤ s.clock →
      Has 0 c f v Texn → Checked c f {s with refs,clock := k} False R (next {s with refs,clock := k} v)) :
    Checked c m s q R (raiseOr out next) := by
  cases h
  case success f refs k v ext typed run hv time =>
    subst run
    exact .success f refs k v ext typed rfl hv time
  case raised f refs k v ext typed run hv no =>
    subst run
    exact (tail f refs k v typed ext less hv).chain ext (fun a => (no a).elim) no
  case timeout f refs ext typed run no =>
    subst run
    exact .timeout f refs ext typed rfl no

/-- Finish without touching the state. -/
theorem Checked.pure {q : Prop} {R : StoreTypes → A → Prop} {v} (hs : StoreOK c s.refs m) (hv : R m v) :
    Checked c m s q R (s,.val v) :=
  .success m s.refs s.clock v (refl m) hs rfl hv (fun _ => rfl)

def SoundAt.{u} (c : Ctors) (k : Nat) :=
  ∀ ⦃g d e t⦄, Base g d → Typed g d e t → Safe.{u} k 0 c g d e t

theorem dispatchSound {α : Type u} {s : State α} {op t vs ts}
    (ok : ctOK c) (ih : ∀ l < k, SoundAt.{u} c l) (le : s.clock ≤ k)
    (hs : StoreOK c s.refs m) (hop : typeOp op ts t) (free : checkFree 0 [] t)
    (args : listRel (Has 0 c m) vs.reverse ts) :
    Checked c m s (op ≠ .call) (fun f v => Has 0 c f v t) (dispatch evalOne op s vs) := by
  unfold dispatch
  split
  · subst op
    obtain ⟨env,e,g,d,h,he,typed,run⟩ := opAppSound ok hop args
    rw [run]
    dsimp only
    split
    · exact .timeout m s.refs (refl m) hs (by rw [← ‹s.clock = 0›]; rfl) (fun no => no rfl)
    · have lt : (decClock s).clock < k := by simp [decClock]; omega
      have body := ih _ lt h typed (decClock s) m env (Nat.le_refl _) hs he
      exact Checked.chain (s := s) (refs := s.refs) (ticks := s.clock - 1) body (refl m)
        (fun no => False.elim (no rfl)) (fun no => False.elim (no rfl))
  · rename_i other
    obtain ⟨f,store,v,ext,typed,run,hv⟩ := primitive s.ffi ok hs other hop free args
    refine .success f store s.clock v ext typed ?_ hv (fun _ => rfl)
    unfold applyOp
    erw [run]
    rfl

end Hol2Lean.CakeML.Ref
