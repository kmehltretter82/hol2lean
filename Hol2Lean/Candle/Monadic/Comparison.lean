import Hol2Lean.Candle.Monadic.Alignment

/- Compare the generated operation with the handwritten one used by the
   OpenTheory replay. They work with independent states. Neither operation
   reads the state or changes it, even on malformed inputs. -/
namespace Hol2Lean.Candle.Monadic
open Synth (H_type H_term)

def readType : H_type → HolType :=
  Synth.typeFold HolType.tyvar (fun n _ args => .tyapp n args)

def readTerm : H_term → Term
  | .Var n a => .var n (readType a)
  | .Const n a => .const n (readType a)
  | .Comb f x => .comb (readTerm f) (readTerm x)
  | .Abs v b => .abs (readTerm v) (readTerm b)

def readThm : H_thm → Thm
  | .Sequent l t => .sequent (l.map readTerm) (readTerm t)

def readResult (f : α → β) : Exc α H_hol_exn → Exc β HolExn
  | .success a => .success (f a)
  | .failure (.Failure msg) => .failure (.failure msg)
  | .failure (.Clash t) => .failure (.clash (readTerm t))

def Same (f : α → β) (g : M H_hol_refs α H_hol_exn) (hand : M Refs β HolExn) :=
  ∀ s r, (g s).2 = s ∧ hand r = (readResult f (g s).1, r)

theorem Same.bind {f : α → β} {g h} (agree : Same f g h)
    {k : γ → δ} {next : α → M H_hol_refs γ H_hol_exn} {other : β → M Refs δ HolExn}
    (step : ∀ a, Same k (next a) (other (f a))) :
    Same k (stExBind g next) (stExBind h other) := by
  intro s r
  have a := agree s r
  generalize e : g s = p at a
  obtain ⟨u,t⟩ := p
  have ts : t = s := a.1
  cases u with
  | success x => simpa only [stExBind, e, a.2, readResult, ts] using step x s r
  | failure ex => cases ex <;> simp only [stExBind, e, a.2, readResult, ts, and_self]

theorem typeOf_agrees (t) : Same readType (h_type_of t) (typeOf (readTerm t)) := by
  induction t with
  | Var | Const => rw [h_type_of]; exact fun _ _ => ⟨rfl,rfl⟩
  | Comb f x ih _ =>
    rw [h_type_of, readTerm, typeOf]
    apply ih.bind
    rintro (_ | ⟨_, _ | ⟨_, _ | _⟩⟩) <;> exact fun _ _ => ⟨rfl,rfl⟩
  | Abs v b _ ih =>
    cases v <;> rw [h_type_of] <;> try exact fun _ _ => ⟨rfl,rfl⟩
    case Var =>
      simp only [Synth.h_term_CASE, readTerm, typeOf]
      exact ih.bind (fun _ _ _ => ⟨rfl,rfl⟩)

theorem safeMkEq_agrees (x y) : Same readTerm (h_safe_mk_eq x y) (safeMkEq (readTerm x) (readTerm y)) := by
  unfold h_safe_mk_eq safeMkEq
  exact (typeOf_agrees x).bind fun _ _ _ => ⟨rfl,rfl⟩

theorem REFL_agrees (t) : Same readThm (h_REFL t) (REFL (readTerm t)) := by
  unfold h_REFL REFL
  exact (safeMkEq_agrees t t).bind fun _ _ _ => ⟨rfl,rfl⟩

/-- A successful generated REFL produces a derivable theorem in the
    handwritten model whenever the input is well formed in that context. -/
theorem REFL_sound (defs : Context) (t : H_term) (s s' : H_hol_refs) (th : H_thm)
    (ctx : CONTEXT standard defs) (ht : TERM standard defs (readTerm t))
    (run : h_REFL t s = (.success th, s')) : s' = s ∧ THM standard defs (readThm th) := by
  have agrees := REFL_agrees t s default
  rw [run] at agrees
  have sound := derivesREFL (o := standard)
    (preservesStandard initCtxt defs ctx (initTheoryOk standard)) ht default
  have e : Thm.sequent [] (equation (readTerm t) (readTerm t)) = readThm th :=
    Exc.success.inj (congrArg Prod.fst (sound.1.symm.trans agrees.2))
  exact ⟨agrees.1, e ▸ sound.2⟩

end Hol2Lean.Candle.Monadic
