import Hol2Lean.CakeML.Preservation

/- The module name, local name and binding types are independent. -/
namespace Hol2Lean.CakeML
open Candle (FMap)
open Candle.Faithful

inductive Ident (M : Type u) (N : Type v) where
  | short (n : N)
  | long (m : M) (i : Ident M N)

instance [h : Nonempty N] : Nonempty (Ident M N) := h.elim fun n => ⟨.short n⟩

def short {N M} (n : N) : Ident M N := .short n
def idCase (i : Ident M N) (s : N → α) (l : M → Ident M N → α) : α :=
  match i with | .short n => s n | .long m j => l m j

def mkId : List M → N → Ident M N
  | [], n => .short n
  | m :: ms, n => .long m (mkId ms n)

def localName : Ident M N → N
  | .short n => n
  | .long _ i => localName i

def modules : Ident M N → List M
  | .short _ => []
  | .long m i => m :: modules i

inductive NS (M : Type u) (N : Type v) (V : Type w) where
  | bind (values : List (N × V)) (mods : List (M × NS M N V))

instance : Inhabited (NS M N V) := ⟨.bind [] []⟩

def bind {N V M} (xs : List (N × V)) (ms : List (M × NS M N V)) := NS.bind xs ms

def nsCase (s : NS M N V) (f : List (N × V) → List (M × NS M N V) → α) : α :=
  match s with | .bind xs ms => f xs ms

noncomputable def nsLookup : NS M N V → Ident M N → Option V
  | .bind xs _, .short n => Lib.lookup xs n
  | .bind _ ms, .long m i => Lib.optionCase (Lib.lookup ms m) none (fun s => nsLookup s i)

noncomputable def nsLookupMod : NS M N V → List M → Option (NS M N V)
  | s, [] => some s
  | .bind _ ms, m :: path => Lib.optionCase (Lib.lookup ms m) none (fun s => nsLookupMod s path)

def nsSub (r : Ident M N → A → B → Prop) (s : NS M N A) (t : NS M N B) : Prop :=
  (∀ i a, nsLookup s i = some a → ∃ b, nsLookup t i = some b ∧ r i a b) ∧
  ∀ p, nsLookupMod t p = none → nsLookupMod s p = none

def nsAll2 (r : Ident M N → A → B → Prop) (s : NS M N A) (t : NS M N B) : Prop :=
  nsSub r s t ∧ nsSub (fun i b a => r i a b) t s

def nsAll (r : Ident M N → V → Prop) (s : NS M N V) : Prop :=
  ∀ i v, nsLookup s i = some v → r i v

def nsEmpty : NS M N V := .bind [] []

def nsAppend : NS M N V → NS M N V → NS M N V
  | .bind xs ms, .bind ys ns => .bind (xs ++ ys) (ms ++ ns)

def nsLift (m : M) (s : NS M N V) : NS M N V := .bind [] [(m,s)]
def fromList {N V M} (l : List (N × V)) : NS M N V := .bind l []
def nsBind {N V M} (n : N) (v : V) : NS M N V → NS M N V
  | .bind xs ms => .bind ((n,v)::xs) ms

def nsBindList {N V M} (l : List (N × V)) (s : NS M N V) :=
  l.foldr (fun p t => nsBind p.1 p.2 t) s

def nsOptBind {N V M} (n : Option N) (v : V) (s : NS M N V) :=
  Lib.optionCase n s (fun k => nsBind k v s)

def nsSing {N V M} (n : N) (v : V) : NS M N V := nsBind n v nsEmpty

def setSnd (p : α × β) (y : β) := y = p.2
def setImage (f : α → β) (s : α → Prop) (y : β) := ∃ x, y = f x ∧ s x
def bigUnion (s : (α → Prop) → Prop) (x : α) := ∃ t, t x ∧ s t

def fupdateList (m : FMap α β) (l : List (α × β)) := l.foldl fupdate m
def listRel (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => r x y ∧ listRel r xs ys
  | _, _ => False

theorem nsInduct {P : NS M N V → Prop}
    (h : ∀ ms, (∀ p ∈ ms, P p.2) → ∀ xs, P (.bind xs ms)) : ∀ s, P s :=
  NS.rec (motive_1 := P) (motive_2 := fun ms => ∀ p ∈ ms, P p.2)
    (motive_3 := fun p => P p.2) (fun xs ms ih => h ms ih xs)
    nofun (fun _ _ hp ih _ m => (List.mem_cons.mp m).elim (fun e => e ▸ hp) (ih _))
    (fun _ _ hp => hp)

def nsValues : NS M N V → V → Prop
  | .bind xs ms, x => (∃ p ∈ xs, x = p.2) ∨ ∃ p : {p // p ∈ ms}, nsValues p.val.2 x
termination_by s _ => sizeOf s
decreasing_by
  obtain ⟨⟨m,t⟩,hp⟩ := p
  have := List.sizeOf_lt_of_mem hp
  simp at this ⊢
  omega

theorem nsAll2Mono {r q : Ident M N → A → B → Prop} {s : NS M N A} {t : NS M N B}
    (h : nsAll2 r s t) (f : ∀ i a b, r i a b → q i a b) : nsAll2 q s t :=
  ⟨⟨fun i a ha => (h.1.1 i a ha).imp fun b hb => ⟨hb.1, f i a b hb.2⟩, h.1.2⟩,
   ⟨fun i b hb => (h.2.1 i b hb).imp fun a ha => ⟨ha.1, f i a b ha.2⟩, h.2.2⟩⟩

end Hol2Lean.CakeML
