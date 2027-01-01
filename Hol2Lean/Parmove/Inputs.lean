import Hol2Lean.Parmove.Defs
import Hol2Lean.Lib
import Hol2Lean.HOL4
import Hol2Lean.Generate

/- Lean meanings for the HOL4 constants in the parmove article, and one
   tactic for the facts about them that the article takes as inputs. -/
namespace Hol2Lean.Parmove.Inputs
open Classical

export Lib (
  choose arb cond bounded holds letIn update updateList compose every listSet null snoc hd last el
  zip listCase splitAt lookup isSome optionCase pairCase uncurry even odd bit1 bit2 add2 least
  oleast extPoint empty insert union Rtc operators)

noncomputable section
abbrev Moves (α : Type u) := List (Option α × Option α)
def noRead (μ : List (α × α)) (d : α) : Prop := d ∉ μ.map Prod.snd
inductive Step : State α → State α → Prop
  | self {μ₁ r μ₂ σ τ} : Step (μ₁ ++ [(r, r)] ++ μ₂, σ, τ) (μ₁ ++ μ₂, σ, τ)
  | start {μ₁ d s μ₂ τ} : Step (μ₁ ++ [(d, s)] ++ μ₂, [], τ) (μ₁ ++ μ₂, [(d, s)], τ)
  | extend {μ₁ r d μ₂ s σ τ} :
      Step (μ₁ ++ [(r, d)] ++ μ₂, [(d, s)] ++ σ, τ) (μ₁ ++ μ₂, [(r, d), (d, s)] ++ σ, τ)
  | save {μ σ d s τ} : Step (μ, σ ++ [(d, s)], τ) (μ, σ ++ [(d, none)], [(none, s)] ++ τ)
  | emit {μ dn sn σ d₀ s₀ τ} : noRead μ dn ∧ dn ≠ s₀ →
      Step (μ, [(dn, sn)] ++ σ ++ [(d₀, s₀)], τ) (μ, σ ++ [(d₀, s₀)], [(dn, sn)] ++ τ)
  | finish {μ d s τ} : noRead μ d → Step (μ, [(d, s)], τ) (μ, [], [(d, s)] ++ τ)
inductive DStep : State α → State α → Prop
  | self {r μ τ} : DStep ([(r, r)] ++ μ, [], τ) (μ, [], τ)
  | start {d s μ τ} : s ≠ d → DStep ([(d, s)] ++ μ, [], τ) (μ, [(d, s)], τ)
  | extend {μ₁ r d μ₂ s σ τ} : noRead μ₁ d →
      DStep (μ₁ ++ [(r, d)] ++ μ₂, [(d, s)] ++ σ, τ) (μ₁ ++ μ₂, [(r, d), (d, s)] ++ σ, τ)
  | save {μ r s σ d τ} : noRead μ r →
      DStep (μ, [(r, s)] ++ σ ++ [(d, r)], τ) (μ, σ ++ [(d, none)], [(r, s), (none, r)] ++ τ)
  | emit {μ dn sn σ d₀ s₀ τ} : noRead μ dn ∧ dn ≠ s₀ →
      DStep (μ, [(dn, sn)] ++ σ ++ [(d₀, s₀)], τ) (μ, σ ++ [(d₀, s₀)], [(dn, sn)] ++ τ)
  | finish {μ d s τ} : noRead μ d → DStep (μ, [(d, s)], τ) (μ, [], [(d, s)] ++ τ)
def windmill (moves : List (α × α)) : Prop := Parmove.windmill moves
def path : List (α × α) → Prop
  | [] | [_] => True
  | (_, s) :: (d, s') :: p => s = d ∧ path ((d, s') :: p)
def wf (st : Moves α × Moves α × β) : Prop :=
  windmill (st.1 ++ st.2.1) ∧ every isSome (st.1.map Prod.fst) ∧ every isSome (st.1.map Prod.snd) ∧
  (¬null st.2.1 → every isSome (st.2.1.dropLast.map Prod.snd)) ∧
  every isSome (st.2.1.map Prod.fst) ∧ path st.2.1
def parsem (μ : List (α × α)) (ρ : α → β) : α → β := Parmove.parsem μ ρ
def seqsem (μ : List (α × α)) (ρ : α → β) : α → β := Parmove.seqsem μ ρ
def sem (st : List (α × α) × List (α × α) × List (α × α)) (ρ : α → β) : α → β :=
  parsem (st.1 ++ st.2.1) (seqsem st.2.2.reverse ρ)
def fstep (st : State α) : State α := Parmove.fstep st
def pmov (st : State α) : State α := Parmove.pmov st
def parmove (xs : List (α × α)) : Moves α := Parmove.parmove xs
end

def symbols : List (String × String) := Lib.symbols ++ [
  ("HOL4.parmoveDefs.dstep", "DStep"), ("HOL4.parmoveDefs.eqenv", "eqenv"),
  ("HOL4.parmoveDefs.fstep", "fstep"), ("HOL4.parmoveDefs.parmove", "parmove"),
  ("HOL4.parmoveDefs.parsem", "parsem"), ("HOL4.parmoveDefs.path", "path"), ("HOL4.parmoveDefs.pmov", "pmov"),
  ("HOL4.parmoveDefs.sem", "sem"), ("HOL4.parmoveDefs.seqsem", "seqsem"), ("HOL4.parmoveDefs.step", "Step"),
  ("HOL4.parmoveDefs.wf", "wf"), ("HOL4.parmoveDefs.windmill", "windmill")]

def interpretation : Check Render.Interpretation :=
  HOL4.interpretation (include_str "../../experiments/parmove/parmove.tsv") operators symbols

macro "hol_input" : tactic => `(tactic| first
  | rfl
  | (intros; rfl)
  | (simp only [All, Imp, id, compose, letIn, holds, bounded, funext_iff]; grind)
  | (simp [All, Imp, cond, holds, letIn, bounded, compose, every, listSet, null, snoc, hd, last, el, zip, listCase,
      lookup, isSome, optionCase, pairCase, uncurry, even, odd, bit1, bit2, add2, empty, insert, union,
      funext_iff, update, path] <;> grind [cases Option]))

end Hol2Lean.Parmove.Inputs
