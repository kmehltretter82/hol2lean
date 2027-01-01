import Hol2Lean.Parmove.Defs
import Hol2Lean.HOL4
import Hol2Lean.Generate

/- Lean meanings for the HOL4 constants in the parmove article, and one
   tactic for the facts about them that the article takes as inputs. -/
namespace Hol2Lean.Parmove.Inputs
open Classical

noncomputable section
def choose [Nonempty α] (p : α → Prop) : α := Classical.epsilon p
def arb [Nonempty α] : α := Classical.epsilon fun _ => True
def cond (p : Prop) (x y : α) : α := if p then x else y
def bounded (_ : Prop) : Prop := True
def holds (x : α) (p : α → Prop) : Prop := p x
def letIn (f : α → β) (x : α) : β := f x
def update (a : α) (b : β) (f : α → β) : α → β := fun c => if a = c then b else f c
def updateList (f : α → β) (l : List (α × β)) : α → β := l.foldl (fun f p => update p.1 p.2 f) f
def compose {γ β α} (f : γ → β) (g : α → γ) (x : α) : β := f (g x)
def every (p : α → Prop) (l : List α) : Prop := ∀ x ∈ l, p x
def listSet (l : List α) (x : α) : Prop := x ∈ l
def null (l : List α) : Prop := l = []
def snoc (x : α) (l : List α) : List α := l ++ [x]
def hd [Nonempty α] : List α → α | x :: _ => x | [] => arb
def last [Nonempty α] : List α → α | [] => arb | [x] => x | _ :: y :: t => last (y :: t)
def el [Nonempty α] : Nat → List α → α | 0, l => hd l | n + 1, l => el n l.tail
def zip (p : List α × List β) : List (α × β) := p.1.zip p.2
def listCase (l : List α) (b : β) (f : α → List α → β) : β := match l with | [] => b | h :: t => f h t
def splitAt (P : Nat → α → Prop) (k : List α → List α → β) : List α → β
  | [] => k [] []
  | h :: t => if P 0 h then k [] (h :: t) else splitAt (fun i => P (i + 1)) (fun l r => k (h :: l) r) t
def lookup : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: l, x => if a = x then some b else lookup l x
def isSome (o : Option α) : Prop := o.isSome
def optionCase (o : Option α) (b : β) (f : α → β) : β := match o with | none => b | some x => f x
def pairCase (p : α × β) (f : α → β → γ) : γ := f p.1 p.2
def uncurry (f : α → β → γ) (p : α × β) : γ := f p.1 p.2
def even (n : Nat) : Prop := n % 2 = 0
def odd (n : Nat) : Prop := n % 2 = 1
def bit1 (n : Nat) : Nat := 2 * n + 1
def bit2 (n : Nat) : Nat := 2 * n + 2
def add2 (n : Nat) : Nat := n + 2
def least (P : Nat → Prop) : Nat := Classical.epsilon fun n => P n ∧ ∀ m < n, ¬P m
def oleast (P : Nat → Prop) : Option Nat := if ∃ n, P n then some (least P) else none
def extPoint [Nonempty α] [Nonempty β] (f g : α → β) : α := Classical.epsilon fun x => f x = g x → f = g
def empty (_ : α) : Prop := False
def insert (a : α) (s : α → Prop) (x : α) : Prop := x = a ∨ s x
def union (s t : α → Prop) (x : α) : Prop := s x ∨ t x
inductive Rtc (R : α → α → Prop) : α → α → Prop
  | refl {x} : Rtc R x x
  | head {x y z} : R x y → Rtc R y z → Rtc R x z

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

def operators : List (String × Nat × String) := [
  ("HOL4.num.num", 0, "Nat"), ("HOL4.option.option", 1, "Option"), ("HOL4.pair.prod", 2, "Prod")]

def symbols : List (String × String) := [
  ("HOL4.While.LEAST", "least"), ("HOL4.While.OLEAST", "oleast"), ("HOL4.alist.ALOOKUP", "lookup"),
  ("HOL4.arithmetic.*", "Nat.mul"), ("HOL4.arithmetic.+", "Nat.add"), ("HOL4.arithmetic.-", "Nat.sub"),
  ("HOL4.arithmetic.<=", "Nat.le"), ("HOL4.arithmetic.>", "GT.gt Nat _"), ("HOL4.arithmetic.>=", "GE.ge Nat _"),
  ("HOL4.arithmetic.BIT1", "bit1"), ("HOL4.arithmetic.BIT2", "bit2"), ("HOL4.arithmetic.EVEN", "even"),
  ("HOL4.arithmetic.EXP", "Nat.pow"), ("HOL4.arithmetic.ODD", "odd"), ("HOL4.arithmetic.ZERO", "Nat.zero"),
  ("HOL4.bool.?", "Exists"), ("HOL4.bool.ARB", "arb!"), ("HOL4.bool.BOUNDED", "bounded"),
  ("HOL4.bool.COND", "cond"), ("HOL4.bool.F", "False"), ("HOL4.bool.IN", "holds"),
  ("HOL4.bool.LET", "letIn"), ("HOL4.bool.\\\\/", "Or"), ("HOL4.bool.~", "Not"),
  ("HOL4.combin.I", "id"), ("HOL4.combin.UPDATE", "update"), ("HOL4.combin.o", "compose"),
  ("HOL4.list.ALL_DISTINCT", "List.Nodup"), ("HOL4.list.DROP", "List.drop"), ("HOL4.list.EL", "el!"),
  ("HOL4.list.EVERY", "every"), ("HOL4.list.FRONT", "List.dropLast"), ("HOL4.list.HD", "hd!"),
  ("HOL4.list.LAST", "last!"), ("HOL4.list.LENGTH", "List.length"), ("HOL4.list.LIST_TO_SET", "listSet"),
  ("HOL4.list.MAP", "List.map"), ("HOL4.list.NULL", "null"), ("HOL4.list.SNOC", "snoc"),
  ("HOL4.list.TAKE", "List.take"), ("HOL4.list.TL", "List.tail"), ("HOL4.list.ZIP", "zip"),
  ("HOL4.list.list_CASE", "listCase"), ("HOL4.list.splitAtPki", "splitAt"), ("HOL4.marker.Abbrev", "id Prop"),
  ("HOL4.min.@", "choose!"), ("HOL4.misc.UPDATE_LIST", "updateList"), ("HOL4.normalForms.EXT_POINT", "extPoint!"),
  ("HOL4.num.0", "Nat.zero"), ("HOL4.num.SUC", "Nat.succ"), ("HOL4.numeral.iZ", "id Nat"),
  ("HOL4.numeral.iiSUC", "add2"), ("HOL4.option.IS_SOME", "isSome"), ("HOL4.option.NONE", "Option.none"),
  ("HOL4.option.OPTION_MAP", "Option.map"), ("HOL4.option.SOME", "Option.some"),
  ("HOL4.option.option_CASE", "optionCase"), ("HOL4.pair.,", "Prod.mk"), ("HOL4.pair.FST", "Prod.fst"),
  ("HOL4.pair.SND", "Prod.snd"), ("HOL4.pair.UNCURRY", "uncurry"), ("HOL4.pair.pair_CASE", "pairCase"),
  ("HOL4.parmoveDefs.dstep", "DStep"), ("HOL4.parmoveDefs.eqenv", "eqenv"), ("HOL4.parmoveDefs.fstep", "fstep"),
  ("HOL4.parmoveDefs.parmove", "parmove"), ("HOL4.parmoveDefs.parsem", "parsem"), ("HOL4.parmoveDefs.path", "path"),
  ("HOL4.parmoveDefs.pmov", "pmov"), ("HOL4.parmoveDefs.sem", "sem"), ("HOL4.parmoveDefs.seqsem", "seqsem"),
  ("HOL4.parmoveDefs.step", "Step"), ("HOL4.parmoveDefs.wf", "wf"), ("HOL4.parmoveDefs.windmill", "windmill"),
  ("HOL4.pred_set.EMPTY", "empty"), ("HOL4.pred_set.INSERT", "insert"), ("HOL4.pred_set.UNION", "union"),
  ("HOL4.prim_rec.<", "Nat.lt"), ("HOL4.prim_rec.PRE", "Nat.pred"), ("HOL4.relation.RTC", "Rtc"),
  ("HOL4.sorting.PERM", "List.Perm"), ("Unwanted.id", "id Nat")]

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
