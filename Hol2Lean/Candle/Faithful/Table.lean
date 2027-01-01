import Hol2Lean.Candle.Extensions
import Hol2Lean.Datatype
import Hol2Lean.Statements

/- The symbol table for Candle's holSyntax, and HOL4's facts about the library
   constants in it. The Candle definitions are those used by REFL_thm. Where
   HOL4 takes arguments in another form, a wrapper below adapts them. -/
namespace Hol2Lean.Candle.Faithful
open Classical Standard
open scoped Hol2Lean.Replay

export Lib (
  choose arb cond holds letIn compose every listSet snoc listCase pairCase uncurry bit1 bit2 empty insert
  Rtc const invImage datatype existsIn filter genlist llex listSize pairSize lex sorted comprehension
  finite toOrdering charLt charSize stringLt)

/- Finite maps. -/

def fempty : FMap α β := alistToFmap []

def fupdate (m : FMap α β) (p : α × β) : FMap α β :=
  ⟨fun a b => (a = p.1 ∧ b = p.2) ∨ (a ≠ p.1 ∧ m.val a b), m.property.elim fun l e => ⟨p :: l, by rw [e]; rfl⟩⟩

def fdom (m : FMap α β) (a : α) : Prop := ∃ b, m.val a b
def frange (m : FMap α β) (b : β) : Prop := ∃ a, m.val a b
noncomputable def flookup (m : FMap α β) (a : α) : Option β :=
  if h : ∃ b, m.val a b then some h.choose else none

private theorem bindingUnique : ∀ {l : List (α × β)} {a b c}, firstBinding l a b → firstBinding l a c → b = c
  | _ :: _, _, _, _, .inl h, .inl k => h.2.trans k.2.symm
  | _ :: _, _, _, _, .inl h, .inr k => absurd h.1 k.1
  | _ :: _, _, _, _, .inr h, .inl k => absurd k.1 h.1
  | _ :: _, _, _, _, .inr h, .inr k => bindingUnique h.2 k.2

theorem flookup_eq (m : FMap α β) (a : α) (b : β) : flookup m a = some b ↔ m.val a b := by
  obtain ⟨_, l, rfl⟩ := m
  unfold flookup
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun k => congrArg some (bindingUnique h.choose_spec k)⟩
  · rename_i h
    exact ⟨nofun, fun k => absurd ⟨b, k⟩ h⟩

theorem fmap_ext {m n : FMap α β} (h : flookup m = flookup n) : m = n :=
  Subtype.ext <| funext fun a => funext fun b => propext <|
    (flookup_eq m a b).symm.trans <| (congrFun h a ▸ Iff.rfl : _ ↔ flookup n a = some b).trans (flookup_eq n a b)

private theorem bindingFilter (x : α) : ∀ (l : List (α × β)) (a : α) (b : β), a ≠ x →
    (firstBinding (l.filter fun p => decide (p.1 ≠ x)) a b ↔ firstBinding l a b)
  | [], _, _, _ => Iff.rfl
  | p :: l, a, b, h => by
    have ih := bindingFilter x l a b h
    by_cases hp : p.1 = x
    · have ne : a ≠ p.1 := fun e => h (e.trans hp)
      rw [List.filter_cons_of_neg (by simp [hp]), ih]
      exact ⟨fun k => .inr ⟨ne, k⟩, fun k => k.elim (fun e => absurd e.1 ne) And.right⟩
    · rw [List.filter_cons_of_pos (by simp [hp])]
      exact or_congr Iff.rfl (and_congr_right fun _ => ih)

private theorem bindingAbsent (x : α) : ∀ (l : List (α × β)) (b : β),
    ¬firstBinding (l.filter fun p => decide (p.1 ≠ x)) x b
  | [], _ => id
  | p :: l, b => by
    have ih := bindingAbsent x l b
    by_cases hp : p.1 = x
    · rw [List.filter_cons_of_neg (by simp [hp])]
      exact ih
    · rw [List.filter_cons_of_pos (by simp [hp])]
      exact fun h => h.elim (fun e => hp e.1.symm) fun k => ih k.2

theorem fmap_induct {P : FMap α β → Prop} (base : P fempty)
    (step : ∀ f, P f → ∀ x y, ¬fdom f x → P (fupdate f (x, y))) : ∀ f, P f := by
  have main : ∀ (n : Nat) (l : List (α × β)), l.length ≤ n → P (alistToFmap l) := by
    intro n
    induction n with
    | zero => intro l h; cases List.length_eq_zero_iff.mp (Nat.le_zero.mp h); exact base
    | succ n ih =>
      intro l h
      cases l with
      | nil => exact base
      | cons p l =>
        let k := l.filter fun q => decide (q.1 ≠ p.1)
        have hk : k.length ≤ n := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)
        have e : alistToFmap (p :: l) = fupdate (alistToFmap k) (p.1, p.2) :=
          Subtype.ext <| funext fun a => funext fun b => propext <| or_congr Iff.rfl
            (and_congr_right fun ne => (bindingFilter p.1 l a b ne).symm)
        exact e ▸ step _ (ih k hk) _ _ fun ⟨b, hb⟩ => bindingAbsent p.1 l b hb
  rintro ⟨_, l, rfl⟩
  exact main _ l (Nat.le_refl _)

/- Names and the result type of INST_CORE. -/

def nameLt : MLString → MLString → Prop := invImage stringLt MLString.bytes
def nameSize (s : MLString) : Nat := 1 + listSize charSize s.bytes

instance [h : Nonempty α] : Nonempty (Result α) := h.elim fun x => ⟨.clash x⟩
def clashed : Result α → α | .clash w | .result w => w
def isResult : Result α → Prop | .clash _ => False | .result _ => True
def isClash : Result α → Prop | .clash _ => True | .result _ => False

noncomputable def revAssocd (a : β) : List (α × β) → α → α
  | [], d => d
  | p :: l, d => if p.2 = a then p.1 else revAssocd a l d
def alphaPair : List (α × α) → α × α → Prop
  | [], t => t.1 = t.2
  | p :: e, t => t = p ∨ (¬p.1 = t.1 ∧ ¬p.2 = t.2 ∧ alphaPair e t)
noncomputable def listInsert (x : α) (l : List α) : List α := if x ∈ l then l else x :: l
noncomputable def listUnion (l k : List α) : List α := l.foldr listInsert k
noncomputable def inorderInsert (x : List UInt8) (l : List (List UInt8)) : List (List UInt8) :=
  filter (fun y => stringLt y x) l ++ ([x] ++ filter (fun y => stringLt x y) l)
noncomputable def stringSort (l : List (List UInt8)) : List (List UInt8) := l.foldr inorderInsert []

end Hol2Lean.Candle.Faithful
