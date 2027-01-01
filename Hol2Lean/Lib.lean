import Hol2Lean.Replay

/- Lean meanings for constants from HOL4's libraries, and proofs of HOL4's
   facts about them. A client lists the facts it needs in an export and adds
   its own constants. It exports the names below into its own namespace,
   because some of them, such as `cond`, also exist in Lean. -/
namespace Hol2Lean.Lib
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

def const (x : α) (_ : β) : α := x
def invImage (R : β → β → Prop) (f : α → β) (x y : α) : Prop := R (f x) (f y)
def datatype (_ : α) : Prop := True
def existsIn (p : α → Prop) (l : List α) : Prop := ∃ x ∈ l, p x
def filter (p : α → Prop) (l : List α) : List α := l.filter fun x => decide (p x)
def genlist (f : Nat → α) : Nat → List α | 0 => [] | n + 1 => snoc (f n) (genlist f n)
def llex (R : α → α → Prop) : List α → List α → Prop
  | [], l => ¬l = []
  | _ :: _, [] => False
  | a :: s, b :: t => R a b ∨ (a = b ∧ llex R s t)
def listSize (f : α → Nat) : List α → Nat | [] => 0 | a :: l => 1 + (f a + listSize f l)
def pairSize (f : α → Nat) (g : β → Nat) (p : α × β) : Nat := 1 + (f p.1 + g p.2)
def lex (R : α → α → Prop) (S : β → β → Prop) (p q : α × β) : Prop := R p.1 q.1 ∨ (p.1 = q.1 ∧ S p.2 q.2)
def sorted (R : α → α → Prop) : List α → Prop | [] => True | [_] => True | a :: b :: l => R a b ∧ sorted R (b :: l)
def comprehension (f : β → α × Prop) (x : α) : Prop := ∃ y, (x, True) = f y
def finite (s : α → Prop) : Prop := ∃ l : List α, ∀ x, s x → x ∈ l
def toOrdering (R : α → α → Prop) (x y : α) : Ordering := if x = y then .eq else if R x y then .lt else .gt

/- HOL4 characters are the numbers below 256. -/
def charLt (a b : UInt8) : Prop := a.toNat < b.toNat
def charSize (_ : UInt8) : Nat := 0
def stringLt : List UInt8 → List UInt8 → Prop
  | _, [] => False
  | [], _ :: _ => True
  | a :: s, b :: t => charLt a b ∨ (a = b ∧ stringLt s t)
end

theorem finite_iff (s : α → Prop) :
    finite s ↔ ∀ P : (α → Prop) → Prop, (P empty ∧ ∀ s, P s → ∀ e, P (insert e s)) → P s := by
  constructor
  · rintro ⟨l, h⟩ P ⟨base, step⟩
    induction l generalizing s with
    | nil => exact (funext fun x => (propext ⟨fun k => absurd (h x k) List.not_mem_nil, False.elim⟩) : s = empty) ▸ base
    | cons a l ih =>
      by_cases ha : s a
      · have e : s = insert a fun x => s x ∧ x ≠ a := by
          funext x; by_cases hx : x = a <;> simp [insert, hx, ha]
        rw [e]
        exact step _ (ih _ fun x hx => (List.mem_cons.mp (h x hx.1)).resolve_left hx.2) a
      · exact ih s fun x hx => (List.mem_cons.mp (h x hx)).resolve_left fun e => ha (e ▸ hx)
  · intro h
    refine h finite ⟨Exists.intro [] nofun, fun s ⟨l, h⟩ e => Exists.intro (e :: l) ?_⟩
    rintro x (rfl | hx)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h x hx)

def operators : List (String × Nat × String) := [
  ("HOL4.num.num", 0, "Nat"), ("HOL4.option.option", 1, "Option"), ("HOL4.pair.prod", 2, "Prod")]

def symbols : List (String × String) := [
  ("HOL4.While.LEAST", "least"), ("HOL4.While.OLEAST", "oleast"), ("HOL4.alist.ALOOKUP", "lookup"),
  ("HOL4.arithmetic.*", "Nat.mul"), ("HOL4.arithmetic.+", "Nat.add"), ("HOL4.arithmetic.-", "Nat.sub"),
  ("HOL4.arithmetic.<=", "Nat.le"), ("HOL4.arithmetic.>", "GT.gt Nat _"),
  ("HOL4.arithmetic.>=", "GE.ge Nat _"), ("HOL4.arithmetic.BIT1", "bit1"), ("HOL4.arithmetic.BIT2", "bit2"),
  ("HOL4.arithmetic.EVEN", "even"), ("HOL4.arithmetic.EXP", "Nat.pow"), ("HOL4.arithmetic.ODD", "odd"),
  ("HOL4.arithmetic.ZERO", "Nat.zero"), ("HOL4.basicSize.pair_size", "pairSize"), ("HOL4.bool.?", "Exists"),
  ("HOL4.bool.ARB", "arb!"), ("HOL4.bool.BOUNDED", "bounded"), ("HOL4.bool.COND", "cond"),
  ("HOL4.bool.DATATYPE", "datatype"), ("HOL4.bool.F", "False"), ("HOL4.bool.IN", "holds"),
  ("HOL4.bool.LET", "letIn"), ("HOL4.bool.\\\\/", "Or"), ("HOL4.bool.~", "Not"), ("HOL4.combin.I", "id"),
  ("HOL4.combin.K", "const"), ("HOL4.combin.UPDATE", "update"), ("HOL4.combin.o", "compose"),
  ("HOL4.list.ALL_DISTINCT", "List.Nodup"), ("HOL4.list.DROP", "List.drop"), ("HOL4.list.EL", "el!"),
  ("HOL4.list.EVERY", "every"), ("HOL4.list.EXISTS", "existsIn"), ("HOL4.list.FILTER", "filter"),
  ("HOL4.list.FLAT", "List.flatten"), ("HOL4.list.FOLDR", "List.foldr"), ("HOL4.list.FRONT", "List.dropLast"),
  ("HOL4.list.GENLIST", "genlist"), ("HOL4.list.HD", "hd!"), ("HOL4.list.LAST", "last!"),
  ("HOL4.list.LENGTH", "List.length"), ("HOL4.list.LIST_TO_SET", "listSet"), ("HOL4.list.LLEX", "llex"),
  ("HOL4.list.MAP", "List.map"), ("HOL4.list.NULL", "null"), ("HOL4.list.SNOC", "snoc"),
  ("HOL4.list.TAKE", "List.take"), ("HOL4.list.TL", "List.tail"), ("HOL4.list.ZIP", "zip"),
  ("HOL4.list.list_CASE", "listCase"), ("HOL4.list.list_size", "listSize"),
  ("HOL4.list.splitAtPki", "splitAt"), ("HOL4.marker.Abbrev", "id Prop"), ("HOL4.min.@", "choose!"),
  ("HOL4.misc.UPDATE_LIST", "updateList"), ("HOL4.normalForms.EXT_POINT", "extPoint!"),
  ("HOL4.num.0", "Nat.zero"), ("HOL4.num.SUC", "Nat.succ"), ("HOL4.numeral.iZ", "id Nat"),
  ("HOL4.numeral.iiSUC", "add2"), ("HOL4.option.IS_SOME", "isSome"), ("HOL4.option.NONE", "Option.none"),
  ("HOL4.option.OPTION_MAP", "Option.map"), ("HOL4.option.SOME", "Option.some"),
  ("HOL4.option.option_CASE", "optionCase"), ("HOL4.pair.,", "Prod.mk"), ("HOL4.pair.FST", "Prod.fst"),
  ("HOL4.pair.LEX", "lex"), ("HOL4.pair.SND", "Prod.snd"), ("HOL4.pair.UNCURRY", "uncurry"),
  ("HOL4.pair.pair_CASE", "pairCase"), ("HOL4.pred_set.EMPTY", "empty"), ("HOL4.pred_set.FINITE", "finite"),
  ("HOL4.pred_set.GSPEC", "comprehension"), ("HOL4.pred_set.INSERT", "insert"),
  ("HOL4.pred_set.UNION", "union"), ("HOL4.prim_rec.<", "Nat.lt"), ("HOL4.prim_rec.PRE", "Nat.pred"),
  ("HOL4.relation.RTC", "Rtc"), ("HOL4.relation.inv_image", "invImage"), ("HOL4.sorting.PERM", "List.Perm"),
  ("HOL4.sorting.SORTED", "sorted"), ("HOL4.string.CHR", "UInt8.ofNat"), ("HOL4.string.ORD", "UInt8.toNat"),
  ("HOL4.string.char_lt", "charLt"), ("HOL4.string.char_size", "charSize"),
  ("HOL4.string.string_lt", "stringLt"), ("HOL4.ternaryComparisons.EQUAL", "Ordering.eq"),
  ("HOL4.ternaryComparisons.GREATER", "Ordering.gt"), ("HOL4.ternaryComparisons.LESS", "Ordering.lt"),
  ("HOL4.toto.TO_of_LinearOrder", "toOrdering"), ("Unwanted.id", "id Nat")]

/-- Facts that fix the constants without a defining equation. -/
def constructors : List (String × String) := [
  ("HOL4.min.@", "bool_SELECT_AX"), ("HOL4.num.0", "num_NOT_SUC"), ("HOL4.num.SUC", "num_INV_SUC"),
  ("HOL4.list.NIL", "list_NOT_NIL_CONS"), ("HOL4.list.CONS", "list_list_11"),
  ("HOL4.option.NONE", "option_NOT_NONE_SOME"), ("HOL4.option.SOME", "option_SOME_11"),
  ("HOL4.pair.,", "pair_CLOSED_PAIR_EQ"),
  ("HOL4.ternaryComparisons.LESS", "ternaryComparisons_ordering_distinct"),
  ("HOL4.ternaryComparisons.EQUAL", "ternaryComparisons_ordering_distinct"),
  ("HOL4.ternaryComparisons.GREATER", "ternaryComparisons_ordering_distinct"),
  ("HOL4.string.CHR", "string_CHR_ORD"), ("HOL4.string.ORD", "string_ORD_CHR"),
  ("HOL4.relation.RTC", "relation_RTC_INDUCT"), ("HOL4.pred_set.GSPEC", "pred_set_GSPECIFICATION")]

/-- Tactics by HOL4 theory and name. -/
def proofs : List (String × String) := [
  ("bool_T_DEF", "simp"),
  ("bool_F_DEF", "exact propext ⟨False.elim, fun h => h False⟩"),
  ("bool_FORALL_DEF", "funext P
  exact propext ⟨fun h => funext fun x => eq_true (h x), fun h x => of_eq_true (congrFun h x)⟩"),
  ("bool_EXISTS_DEF", "funext P
  exact propext ⟨fun h => Classical.epsilon_spec h, fun h => ⟨_, h⟩⟩"),
  ("bool_AND_DEF", "funext a b
  exact propext ⟨fun h _ k => k h.1 h.2, fun h => h _ And.intro⟩"),
  ("bool_OR_DEF", "funext a b
  exact propext ⟨fun h _ f g => h.elim f g, fun h => h _ Or.inl Or.inr⟩"),
  ("bool_NOT_DEF", "rfl"),
  ("bool_COND_DEF", "funext t a b
  have h : ∃ x, (t = True → x = a) ∧ (t = False → x = b) :=
    ⟨cond t a b, by by_cases h : t <;> simp [cond, h]⟩
  have k := Classical.epsilon_spec h
  by_cases ht : t
  · exact (by simp [cond, ht] : cond t a b = a).trans (k.1 (eq_true ht)).symm
  · exact (by simp [cond, ht] : cond t a b = b).trans (k.2 (eq_false ht)).symm"),
  ("bool_IN_DEF", "rfl"),
  ("bool_LET_DEF", "rfl"),
  ("bool_BOOL_CASES_AX", "exact fun t => Classical.propComplete t"),
  ("bool_ETA_AX", "exact fun _ => rfl"),
  ("bool_SELECT_AX", "exact fun _ x h => Classical.epsilon_spec ⟨x, h⟩"),
  ("combin_UPDATE_def", "exact fun _ _ => rfl"),
  ("combin_o_DEF", "exact fun _ _ => rfl"),
  ("combin_I_THM", "exact fun _ => rfl"),
  ("num_NOT_SUC", "exact fun _ => nofun"),
  ("num_INV_SUC", "exact fun _ _ => Nat.succ.inj"),
  ("num_INDUCTION", "exact fun _ h n => Nat.rec h.1 h.2 n"),
  ("pair_FST", "exact fun _ _ => rfl"),
  ("pair_SND", "exact fun _ _ => rfl"),
  ("pair_PAIR", "exact fun _ => rfl"),
  ("pair_CLOSED_PAIR_EQ", "exact fun _ _ _ _ => Prod.mk.injEq _ _ _ _"),
  ("pair_UNCURRY", "exact fun _ _ => rfl"),
  ("pair_pair_CASE_def", "exact fun _ _ => rfl"),
  ("option_NOT_NONE_SOME", "exact fun _ => nofun"),
  ("option_SOME_11", "exact fun _ _ => Option.some.injEq _ _"),
  ("option_option_induction", "exact fun _ h x => Option.rec h.1 h.2 x"),
  ("option_IS_SOME_DEF", "simp [All, isSome]"),
  ("list_NOT_NIL_CONS", "exact fun _ _ => nofun"),
  ("list_list_11", "exact fun _ _ _ _ => List.cons.injEq _ _ _ _"),
  ("list_list_INDUCT", "exact fun _ h l => List.rec h.1 (fun a t ih => h.2 t ih a) l"),
  ("list_list_case_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("list_APPEND", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_MAP", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_EVERY_DEF", "simp [All, every]"),
  ("list_NULL_DEF", "simp [All, null]"),
  ("list_REVERSE_DEF", "exact ⟨rfl, fun _ _ => List.reverse_cons⟩"),
  ("list_SNOC", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("list_FRONT_DEF", "refine ⟨rfl, fun h t => ?_⟩
  cases t <;> simp [cond]"),
  ("list_LAST_DEF", "intro h t
  cases t <;> simp [cond, last]"),
  ("list_LIST_TO_SET_DEF", "simp [All, listSet]"),
  ("list_ALL_DISTINCT", "simp [All, holds, listSet]"),
  ("list_ZIP_def", "exact ⟨fun _ => rfl, fun l => by cases l <;> rfl, fun _ _ _ _ => rfl⟩"),
  ("list_splitAtPki_def", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("misc_UPDATE_LIST_THM", "exact fun _ => ⟨rfl, fun _ _ => rfl⟩"),
  ("bool_DATATYPE_TAG_DEF", "rfl"),
  ("combin_K_THM", "exact fun _ _ => rfl"),
  ("prim_rec_LESS_THM", "intro m n
  exact propext (show m < n + 1 ↔ m = n ∨ m < n by omega)"),
  ("prim_rec_NOT_LESS_0", "exact Nat.not_lt_zero"),
  ("arithmetic_ADD", "exact ⟨Nat.zero_add, Nat.succ_add⟩"),
  ("arithmetic_BIT1", "intro n
  show 2 * n + 1 = n + (n + 1)
  omega"),
  ("arithmetic_BIT2", "intro n
  show 2 * n + 2 = n + (n + 2)
  omega"),
  ("arithmetic_NUMERAL_DEF", "exact fun _ => rfl"),
  ("arithmetic_ALT_ZERO", "rfl"),
  ("pair_LEX_DEF", "exact fun _ _ => rfl"),
  ("basicSize_pair_size_def", "exact fun _ _ _ _ => rfl"),
  ("list_EXISTS_DEF", "simp [All, existsIn]"),
  ("list_FILTER", "refine ⟨fun _ => rfl, fun P h t => ?_⟩
  by_cases hp : P h <;> simp [filter, cond, hp]"),
  ("list_FLAT", "exact ⟨rfl, fun _ _ => List.flatten_cons⟩"),
  ("list_FOLDR", "exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("list_GENLIST", "exact ⟨fun _ => rfl, fun _ _ => rfl⟩"),
  ("list_LENGTH", "exact ⟨rfl, fun _ _ => rfl⟩"),
  ("list_LLEX_def", "refine ⟨fun _ _ => rfl, fun R a s l => ?_⟩
  cases l with
  | nil => rfl
  | cons b t => by_cases h : R a b <;> by_cases e : a = b <;> simp_all [llex, listCase, cond]"),
  ("list_list_size_def", "exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩"),
  ("pred_set_GSPECIFICATION", "exact fun _ _ => rfl"),
  ("pred_set_EMPTY_DEF", "rfl"),
  ("pred_set_INSERT_DEF", "intro x s
  funext y
  simp [insert, comprehension, holds]"),
  ("pred_set_FINITE_DEF", "exact fun s => propext (Lib.finite_iff s)"),
  ("relation_RTC_RULES", "exact fun _ => ⟨fun _ => .refl, fun _ _ _ h => .head h.1 h.2⟩"),
  ("relation_RTC_INDUCT", "intro R P h x y r
  induction r with
  | refl => exact h.1 _
  | head s _ ih => exact h.2 _ _ _ ⟨s, ih⟩"),
  ("relation_inv_image_def", "exact fun _ _ => rfl"),
  ("sorting_SORTED_DEF", "exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩"),
  ("string_CHR_ORD", "exact fun _ => UInt8.ofNat_toNat"),
  ("string_ORD_CHR", "intro r
  exact propext (show r < 256 ↔ (UInt8.ofNat r).toNat = r by simp only [UInt8.toNat_ofNat']; omega)"),
  ("string_char_lt_def", "exact fun _ _ => rfl"),
  ("string_string_lt_def", "refine ⟨fun s => ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  cases s <;> rfl"),
  ("string_char_size_def", "exact fun _ => rfl"),
  ("ternaryComparisons_ordering_distinct", "simp"),
  ("ternaryComparisons_ordering_nchotomy", "intro a
  cases a <;> simp"),
  ("toto_TO_of_LinearOrder", "exact fun _ _ _ => rfl")]

end Hol2Lean.Lib
