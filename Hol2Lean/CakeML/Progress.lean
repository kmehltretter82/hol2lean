import Hol2Lean.CakeML.Calls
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

/-- No function entry along the evaluated syntax. Creating a closure is free. -/
def quiet : Expr → Prop
  | .app op es => op ≠ .call ∧ ∀ e ∈ es, quiet e
  | .letE _ e body => quiet e ∧ quiet body
  | .letrec _ body => quiet body
  | _ => True

/-- A timeout preserves all effects up to the failed call. Both outcomes
    preserve stamps and the FFI. Call-free syntax always returns at full clock. -/
inductive Checked (c : Ctors) (m : StoreTypes) (s : State α) (q : Prop)
    (R : StoreTypes → A → Prop) (out : State α × Result A Val) : Prop where
  | success (f refs k v) : storeTypeExtension m f → StoreOK c refs f →
      out = ({s with refs,clock := k},.val v) → R f v → (q → k = s.clock) → Checked c m s q R out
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
      case timeout j rs later out rest nq =>
        exact .timeout j rs (trans ext later) out (by simp only [rest]; rfl) (fun q => nq (fun x hx => q x (.tail e hx)))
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
  | .timeout j rs later typed run no =>
    .timeout j rs (trans ext later) typed run (fun a => no (implies a))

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
