import Hol2Lean.CakeML.Matching

/- HOL4's finite Cartesian products and machine words. A word is a function
   from an index type into Prop. HOL4 numbers the indices with a choice
   function, and here the numbering is equally unspecified. The theorems
   cover all operations, but a program that inspects a bit does not terminate. -/
namespace Hol2Lean.CakeML.Words
open Ref

inductive Itself (α : Type) where
  | mk
  deriving Inhabited

theorem nodupCover (l : List α) : ∃ k : List α, k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],.nil,fun _ => .rfl⟩
  | cons a l ih =>
    obtain ⟨k,nd,same⟩ := ih
    by_cases h : a ∈ l
    · refine ⟨k,nd,fun x => (same x).trans ⟨List.mem_cons_of_mem _,fun m => ?_⟩⟩
      exact (List.mem_cons.mp m).elim (fun e => e ▸ h) id
    · exact ⟨a::k,List.nodup_cons.mpr ⟨fun m => h ((same a).mp m),nd⟩,fun x => by simp [same]⟩

theorem sameLength {k l : List α} (hk : k.Nodup) (hl : l.Nodup) (same : ∀ x, x ∈ k ↔ x ∈ l) :
    k.length = l.length :=
  ((List.perm_ext_iff_of_nodup hk hl).mpr same).length_eq

abbrev Listing (α : Type) := {l : List α // l.Nodup ∧ ∀ x, x ∈ l}

theorem finiteListing (h : Lib.finite fun _ : α => True) : Nonempty (Listing α) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨k,nd,same⟩ := nodupCover l
  exact ⟨⟨k,nd,fun x => (same x).mpr (hl x trivial)⟩⟩

theorem Listing.finite (l : Listing α) : Lib.finite fun _ : α => True := ⟨l.1,fun x _ => l.2.2 x⟩

theorem indexInjective (h : Lib.finite fun _ : ι => True) {i j : ι}
    (e : (Quot.mk _ i : Index ι) = Quot.mk _ j) : i = j :=
  congrArg (Quot.lift (r := fun _ _ : ι => ¬Lib.finite fun _ : ι => True) id fun _ _ no => (no h).elim) e

def Listing.index (l : Listing ι) : Listing (Index ι) :=
  ⟨l.1.map (Quot.mk _),
    List.pairwise_map.mpr (l.2.1.imp fun ne e => ne (indexInjective l.finite e)),
    fun x => Quot.ind (fun i => List.mem_map.mpr ⟨i,l.2.2 i,rfl⟩) x⟩

theorem infiniteIndex (h : ¬Lib.finite fun _ : ι => True) : ∃ i : Index ι, ∀ x, x = i := by
  have ⟨i⟩ : Nonempty ι := Classical.byContradiction fun no => h ⟨[],fun x => (no ⟨x⟩).elim⟩
  exact ⟨Quot.mk _ i,Quot.ind fun _ => Quot.sound h⟩

instance listing (ι : Type) : Nonempty (Listing (Index ι)) := by
  by_cases h : Lib.finite fun _ : ι => True
  · have ⟨l⟩ := finiteListing h
    exact ⟨l.index⟩
  · obtain ⟨i,all⟩ := infiniteIndex h
    exact ⟨⟨[i],by simp,fun x => by simp [all x]⟩⟩

def indices (ι : Type) : Listing (Index ι) := missing ()

def size (ι : Type) : Nat := (indices ι).1.length

theorem sizeEq (l : Listing (Index ι)) : size ι = l.1.length :=
  sameLength (indices ι).2.1 l.2.1 fun x => ⟨fun _ => l.2.2 x,fun _ => (indices ι).2.2 x⟩

theorem sizeFinite (l : Listing ι) : size ι = l.1.length :=
  (sizeEq l.index).trans (List.length_map _)

theorem sizeInfinite (h : ¬Lib.finite fun _ : ι => True) : size ι = 1 := by
  obtain ⟨i,all⟩ := infiniteIndex h
  exact sizeEq ⟨[i],by simp,fun x => by simp [all x]⟩

theorem sizeUnit : size Unit = 1 := sizeFinite ⟨[()],by simp,fun _ => by simp⟩

def Listing.twice (l : Listing ι) : Listing (Twice ι) :=
  ⟨l.1.map .inl ++ l.1.map .inr,(by
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · exact List.pairwise_map.mpr (l.2.1.imp fun ne e => ne (Sum.inl.inj e))
    · exact List.pairwise_map.mpr (l.2.1.imp fun ne e => ne (Sum.inr.inj e))
    · intro a ha b hb e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      cases e),
    fun x => by cases x <;> simp [l.2.2]⟩

theorem finiteTwice : (Lib.finite fun _ : Twice ι => True) ↔ Lib.finite fun _ : ι => True := by
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨l.map (Sum.elim id id),fun x _ => List.mem_map.mpr ⟨.inl x,hl _ trivial,rfl⟩⟩
  · intro h
    have ⟨l⟩ := finiteListing h
    exact l.twice.finite

theorem sizeTwice (h : Lib.finite fun _ : ι => True) : size (Twice ι) = 2 * size ι := by
  have ⟨l⟩ := finiteListing h
  rw [sizeFinite l.twice,sizeFinite l]
  simp [Listing.twice]; omega

def dimension (_ : Itself ι) : Nat := size ι

/-- The number of elements of a finite set. -/
noncomputable def card (s : α → Prop) : Nat :=
  open Classical in if h : Lib.finite s then
    (Classical.choose (nodupCover ((Classical.choose h).filter fun x => decide (s x)))).length else 0

theorem cardEq {s : α → Prop} {l : List α} (nd : l.Nodup) (same : ∀ x, x ∈ l ↔ s x) : card s = l.length := by
  have h : Lib.finite s := ⟨l,fun x => (same x).mpr⟩
  rw [card,dite_eq_left h]
  have spec := Classical.choose_spec (nodupCover ((Classical.choose h).filter fun x => @decide (s x) (Classical.propDecidable _)))
  refine sameLength spec.1 nd fun x => (spec.2 x).trans ?_
  rw [List.mem_filter,same]
  simp only [decide_eq_true_eq]
  exact ⟨And.right,fun sx => ⟨Classical.choose_spec h x sx,sx⟩⟩

theorem finiteSet {s : α → Prop} (h : Lib.finite s) : ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l ↔ s x := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨k,nd,same⟩ := nodupCover (l.filter fun x => @decide (s x) (Classical.propDecidable _))
  refine ⟨k,nd,fun x => (same x).trans ?_⟩
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  exact ⟨And.right,fun sx => ⟨hl x sx,sx⟩⟩

theorem cardInsert {s : α → Prop} (h : Lib.finite s) (x : α) :
    card (Lib.insert x s) = Lib.cond (s x) (card s) (card s + 1) := by
  obtain ⟨l,nd,same⟩ := finiteSet h
  by_cases sx : s x
  · rw [Lib.cond,ite_eq_left sx]
    congr 1
    funext y
    exact propext ⟨fun m => m.elim (fun e => e ▸ sx) id,.inr⟩
  · rw [Lib.cond,ite_eq_right sx,cardEq nd same]
    exact cardEq (l := x::l) (List.nodup_cons.mpr ⟨fun m => sx ((same x).mp m),nd⟩) fun y => by
      simp [same,Lib.insert]

theorem dimensionEq (i : Itself ι) : dimension i =
    Lib.cond (Lib.finite fun _ : ι => True) (card fun _ : ι => True) 1 := by
  by_cases h : Lib.finite fun _ : ι => True
  · have ⟨l⟩ := finiteListing h
    rw [Lib.cond,ite_eq_left h,cardEq l.2.1 (fun x => iff_true_intro (l.2.2 x))]
    exact sizeFinite l
  · rw [Lib.cond,ite_eq_right h]
    exact sizeInfinite h

instance [h : Nonempty ι] : Nonempty (Index ι) := h.elim fun i => ⟨Quot.mk _ i⟩

/-- The i-th index. Numbers out of range also give some index, as in HOL4. -/
def indexAt [Nonempty ι] (i : Nat) : Index ι :=
  match (indices ι).1[i]? with
  | some j => j
  | none => missing ()

-- HOL4's types are nonempty. The element type needs no such assumption here,
-- but the reader supplies one instance per type argument.
def component {α} [Nonempty α] {ι} [Nonempty ι] (x : Cart α ι) (i : Nat) : α := x (indexAt i)

abbrev Position (j : Index ι) := {n : Nat // (indices ι).1[n]? = some j}

instance (j : Index ι) : Nonempty (Position j) :=
  have ⟨n,h⟩ := List.mem_iff_getElem?.mp ((indices ι).2.2 j)
  ⟨n,h⟩

def position (j : Index ι) : Position j := missing ()

def tabulate (g : Nat → α) : Cart α ι := fun j => g (position j).1

theorem positionEq {j : Index ι} {n : Nat} (h : (indices ι).1[n]? = some j) : (position j).1 = n := by
  have h' := (position j).2
  have lt := (List.getElem?_eq_some_iff.mp h').1
  exact (List.Nodup.getElem?_inj lt (indices ι).2.1).mp (h'.trans h.symm)

theorem componentAt [Nonempty α] [Nonempty ι] (x : Cart α ι) (j : Index ι) : component x (position j).1 = x j := by
  rw [component,indexAt,(position j).2]

theorem positionLt (j : Index ι) : (position j).1 < size ι := (List.getElem?_eq_some_iff.mp (position j).2).1

theorem componentTabulate [Nonempty α] [Nonempty ι] (g : Nat → α) {i : Nat} (h : i < size ι) :
    component (tabulate g : Cart α ι) i = g i := by
  have e : (indices ι).1[i]? = some (indices ι).1[i] := List.getElem?_eq_getElem h
  rw [component,indexAt,e]
  exact congrArg g (positionEq e)

theorem cartEq [Nonempty α] [Nonempty ι] (x y : Cart α ι) :
    x = y ↔ ∀ i < size ι, component x i = component y i := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    funext j
    rw [← componentAt x,← componentAt y]
    exact h _ (positionLt j)

def setComponent {α} [Nonempty α] {ι} [Nonempty ι] (i : Nat) (v : α) (x : Cart α ι) : Cart α ι :=
  tabulate fun c => if i = c then v else component x c

def mod2 (x n : Nat) : Nat := n % 2 ^ x
def div2 (x n : Nat) : Nat := n / 2 ^ x
def bitRange (h l n : Nat) : Nat := mod2 (h + 1 - l) (div2 l n)
def testBit (b n : Nat) : Prop := bitRange b b n = 1
noncomputable def setBit (b : Prop) (n : Nat) : Nat := Lib.cond b (2 ^ n) 0

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

abbrev Word (ι : Type) := Cart Prop ι

variable {ι : Type} [Nonempty ι]

def dimword (_ : Itself ι) : Nat := 2 ^ size ι
def toNat (w : Word ι) : Nat := sumTo (size ι) fun i => if checkProp (component w i) then 2 ^ i else 0
def ofNat (n : Nat) : Word ι := tabulate fun i => testBit i n
def negate (w : Word ι) : Word ι := ofNat (2 ^ size ι - toNat w)
def add (v w : Word ι) : Word ι := ofNat (toNat v + toNat w)
def subtract (v w : Word ι) : Word ι := add v (negate w)
def both (v w : Word ι) : Word ι := tabulate fun i => component v i ∧ component w i
def either (v w : Word ι) : Word ι := tabulate fun i => component v i ∨ component w i
def differ (v w : Word ι) : Word ι := tabulate fun i => ¬(component v i = component w i)
def msb (w : Word ι) : Prop := component w (size ι - 1)
def shiftLeft (w : Word ι) (n : Nat) : Word ι :=
  tabulate fun i => i < size ι ∧ n ≤ i ∧ component w (i - n)
def shiftRight (w : Word ι) (n : Nat) : Word ι :=
  tabulate fun i => i + n < size ι ∧ component w (i + n)
def shiftSigned (w : Word ι) (n : Nat) : Word ι :=
  tabulate fun i => if size ι ≤ i + n then msb w else component w (i + n)
def rotate (w : Word ι) (n : Nat) : Word ι := tabulate fun i => component w ((i + n) % size ι)
def ofInt (i : Int) : Word ι := if i < 0 then negate (ofNat (-i).natAbs) else ofNat i.natAbs

def charToWord (c : UInt8) : Byte := ofNat c.toNat
def wordToChar (w : Byte) : UInt8 := .ofNat (toNat w)

theorem checkSetBit (p : Prop) (n : Nat) : (if checkProp p then 2 ^ n else 0) = setBit p n := by
  by_cases h : p <;> simp [setBit,Lib.cond,h]

theorem sumBound (f : Nat → Prop) : ∀ n, sumTo n (fun i => setBit (f i) i) < 2 ^ n
  | 0 => by simp [sumTo]
  | n+1 => by
    have := sumBound f n
    have : setBit (f n) n ≤ 2 ^ n := by by_cases h : f n <;> simp [setBit,Lib.cond,h]
    rw [sumTo,Nat.pow_succ]; omega

theorem sumInjective {f g : Nat → Prop} : ∀ n,
    sumTo n (fun i => setBit (f i) i) = sumTo n (fun i => setBit (g i) i) → ∀ i < n, f i = g i
  | 0, _, _, h => by omega
  | n+1, e, i, h => by
    have hf := sumBound f n
    have hg := sumBound g n
    rw [sumTo,sumTo] at e
    have top : f n = g n := by
      have yes {p : Prop} (h : p) : setBit p n = 2 ^ n := ite_eq_left h
      have no {p : Prop} (h : ¬p) : setBit p n = 0 := ite_eq_right h
      by_cases a : f n <;> by_cases b : g n
      · exact propext (iff_of_true a b)
      · rw [yes a,no b] at e; omega
      · rw [no a,yes b] at e; omega
      · exact propext (iff_of_false a b)
    rw [top] at e
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | rfl
    · exact sumInjective n (by omega) i lt
    · exact top

theorem toNatEq (w : Word ι) : toNat w = sumTo (size ι) fun i => setBit (component w i) i :=
  congrArg (sumTo _) (funext fun _ => checkSetBit _ _)

theorem toNatInjective {v w : Word ι} (h : toNat v = toNat w) : v = w :=
  (cartEq v w).mpr (sumInjective _ (by simpa only [toNatEq] using h))

/- Integers as infinite sequences of bits. -/
def complement (i : Int) : Int := 0 - i - 1

def natBits (n : Nat) : List Bool :=
  if h : n = 0 then [] else decide (n % 2 = 1) :: natBits (n / 2)
termination_by n
decreasing_by omega

def intBits (i : Int) : List Bool × Bool :=
  if i < 0 then ((natBits (complement i).natAbs).map (!·),true) else (natBits i.natAbs,false)

def bitsNat : List Bool → Nat
  | [] => 0
  | false::bs => 2 * bitsNat bs
  | true::bs => 1 + 2 * bitsNat bs

def bitsInt (p : List Bool × Bool) : Int :=
  if p.2 then complement (Int.ofNat (bitsNat (p.1.map (!·)))) else Int.ofNat (bitsNat p.1)

/-- Combine two sequences. The second components repeat forever. -/
def zipBits (f : β → γ → α) : List β × β → List γ × γ → List α × α
  | ([],r), ([],s) => ([],f r s)
  | ([],r), (b::bs,s) => let q := zipBits f ([],r) (bs,s); (f r b::q.1,q.2)
  | (a::as,r), ([],s) => let q := zipBits f (as,r) ([],s); (f a s::q.1,q.2)
  | (a::as,r), (b::bs,s) => let q := zipBits f (as,r) (bs,s); (f a b::q.1,q.2)
termination_by p q => p.1.length + q.1.length

def intBitwise (f : Bool → Bool → Bool) (i j : Int) : Int := bitsInt (zipBits f (intBits i) (intBits j))

def intAnd := intBitwise (· && ·)
def intOr := intBitwise (· || ·)
def intXor := intBitwise (· != ·)
def intShift (i n : Int) : Int := if 0 ≤ n then i * 2 ^ n.natAbs else i.fdiv (2 ^ n.natAbs)

-- HOL4 states these functions on lists of propositions.
def props (bs : List Bool) : List Prop := bs.map (· = true)
noncomputable def bools (ps : List Prop) : List Bool := ps.map checkProp

theorem checkBool (b : Bool) : checkProp (b = true) = b := by cases b <;> simp
theorem boolsProps (bs : List Bool) : bools (props bs) = bs := by
  simp [bools,props,checkBool,Function.comp_def]
theorem propsBools (ps : List Prop) : props (bools ps) = ps := by
  simp [bools,props,checkPropIff,Function.comp_def]

def natProps (n : Nat) : List Prop := props (natBits n)
def intProps (i : Int) : List Prop × Prop := (props (intBits i).1,(intBits i).2 = true)
noncomputable def propsNat (ps : List Prop) : Nat := bitsNat (bools ps)
noncomputable def propsInt (p : List Prop × Prop) : Int := bitsInt (bools p.1,checkProp p.2)
noncomputable def propBitwise (f : Prop → Prop → Prop) (i j : Int) : Int :=
  propsInt (zipBits f (intProps i) (intProps j))

theorem zipMap {f : Prop → Prop → Prop} {g : Bool → Bool → Bool}
    (h : ∀ a b, g a b = checkProp (f (a = true) (b = true))) (r s : Bool) : ∀ as bs : List Bool,
    zipBits f (props as,r = true) (props bs,s = true) =
      (props (zipBits g (as,r) (bs,s)).1,(zipBits g (as,r) (bs,s)).2 = true)
  | [], [] => by simp [zipBits,props,h,checkPropIff]
  | [], b::bs => by
    have := zipMap h r s [] bs
    simp only [props,List.map_nil,List.map_cons,zipBits] at this ⊢
    simp [this,h,checkPropIff]
  | a::as, [] => by
    have := zipMap h r s as []
    simp only [props,List.map_nil,List.map_cons,zipBits] at this ⊢
    simp [this,h,checkPropIff]
  | a::as, b::bs => by
    have := zipMap h r s as bs
    simp only [props,List.map_cons,zipBits] at this ⊢
    simp [this,h,checkPropIff]

theorem bitwiseEq {f : Prop → Prop → Prop} {g : Bool → Bool → Bool}
    (h : ∀ a b, g a b = true ↔ f (a = true) (b = true)) (i j : Int) : intBitwise g i j = propBitwise f i j := by
  have same a b : g a b = checkProp (f (a = true) (b = true)) := by rw [← propext (h a b),checkBool]
  simp only [propBitwise,propsInt,intProps,zipMap same,boolsProps,checkBool]
  rfl

end Hol2Lean.CakeML.Words
