import Hol2Lean.Article

/- Independent transcription of check/listPilot.txt in the source language.
   Names of bound variables deliberately differ from the raw article. -/
namespace Hol2Lean.Reference
open Ty Term

private def A := param "A"
private def B := param "B"
private def L := Ty.list A
private def binary := fn bool (fn bool bool)
private def top := const "HOL4.bool.T" bool
private def imp := const "HOL4.min.==>" binary
private def conj := const "HOL4.bool./\\\\" binary
private def allC (a : Ty) := const "HOL4.bool.!" (fn (fn a bool) bool)
private def nil := const "HOL4.list.NIL" L
private def cons := const "HOL4.list.CONS" (fn A (fn L L))
private def append := const "HOL4.list.APPEND" (fn L (fn L L))
private def rev := const "HOL4.list.REVERSE" (fn L L)
private def bind (n : String) (a : Ty) (f : Term → Term) :=
  (f (free ⟨n,a⟩)).abstractVar ⟨n,a⟩
private def allT (n : String) (a : Ty) (f : Term → Term) :=
  app (allC a) (bind n a f)

local infixl:80 " ⬝ₕ " => Term.app
local infix:60 " ≐ " => Term.eq

/-- The two primitive sequents in OpenTheory's Term.sml, before any
    defined Boolean constants are available. -/
private def rawTrue :=
  let i := bind "p" bool id
  i ≐ i

private def rawAll (a : Ty) :=
  bind "P" (fn a bool) fun p => p ≐ (bind "z" a fun _ => rawTrue)

def eta : Seq := ⟨[], rawAll (fn A B) ⬝ₕ
  (bind "f" (fn A B) fun f => (bind "x" A fun x => f ⬝ₕ x) ≐ f)⟩

def selection : Seq :=
  let both := bind "p" bool fun p => bind "q" bool fun q =>
    (bind "f" binary fun f => f ⬝ₕ p ⬝ₕ q) ≐
      (bind "g" binary fun g => g ⬝ₕ rawTrue ⬝ₕ rawTrue)
  let implies := bind "p" bool fun p => bind "q" bool fun q => (both ⬝ₕ p ⬝ₕ q) ≐ p
  let sel := const "select" (fn (fn A bool) A)
  ⟨[],rawAll (fn A bool) ⬝ₕ (bind "R" (fn A bool) fun r =>
    rawAll A ⬝ₕ (bind "x" A fun x => implies ⬝ₕ (r ⬝ₕ x) ⬝ₕ (r ⬝ₕ (sel ⬝ₕ r))))⟩

private def logic : List Term := [
  top,
  allT "p" bool fun p => (allT "x" A fun _ => p) ≐ p,
  allT "f" (fn A B) fun f => (bind "x" A fun x => f ⬝ₕ x) ≐ f,
  allC A ≐ (bind "P" (fn A bool) fun p => p ≐ (bind "x" A fun _ => top)),
  allT "x" A fun x => (x ≐ x) ≐ top,
  imp ≐ (bind "p" bool fun p => bind "q" bool fun q => (conj ⬝ₕ p ⬝ₕ q) ≐ p),
  conj ≐ (bind "p" bool fun p => bind "q" bool fun q =>
    (bind "f" binary fun f => f ⬝ₕ p ⬝ₕ q) ≐ (bind "f" binary fun f => f ⬝ₕ top ⬝ₕ top))]

private def inductionLaw := allT "P" (fn L bool) fun p =>
  imp ⬝ₕ (conj ⬝ₕ (p ⬝ₕ nil) ⬝ₕ (allT "xs" L fun xs =>
    imp ⬝ₕ (p ⬝ₕ xs) ⬝ₕ (allT "x" A fun x => p ⬝ₕ (cons ⬝ₕ x ⬝ₕ xs))))
    ⬝ₕ (allT "ys" L fun ys => p ⬝ₕ ys)

private def reverseLaw :=
  conj ⬝ₕ (rev ⬝ₕ nil ≐ nil) ⬝ₕ (allT "x" A fun x => allT "xs" L fun xs =>
    rev ⬝ₕ (cons ⬝ₕ x ⬝ₕ xs) ≐ append ⬝ₕ (rev ⬝ₕ xs) ⬝ₕ (cons ⬝ₕ x ⬝ₕ nil))

private def appendLaw :=
  conj ⬝ₕ (allT "xs" L fun xs => append ⬝ₕ nil ⬝ₕ xs ≐ xs)
    ⬝ₕ (allT "xs" L fun xs => allT "ys" L fun ys => allT "x" A fun x =>
      append ⬝ₕ (cons ⬝ₕ x ⬝ₕ xs) ⬝ₕ ys ≐ cons ⬝ₕ x ⬝ₕ (append ⬝ₕ xs ⬝ₕ ys))

def imports : List Seq :=
  (logic ++ [inductionLaw, reverseLaw, appendLaw]).map fun t => ⟨[],t⟩

def targets : List (String × Seq) := [
  ("APPEND_NIL", ⟨[], allT "xs" L fun xs => append ⬝ₕ xs ⬝ₕ nil ≐ xs⟩),
  ("APPEND_ASSOC", ⟨[], allT "xs" L fun xs => allT "ys" L fun ys => allT "zs" L fun zs =>
    append ⬝ₕ xs ⬝ₕ (append ⬝ₕ ys ⬝ₕ zs) ≐ append ⬝ₕ (append ⬝ₕ xs ⬝ₕ ys) ⬝ₕ zs⟩),
  ("REVERSE_APPEND", ⟨[], allT "xs" L fun xs => allT "ys" L fun ys =>
    rev ⬝ₕ (append ⬝ₕ xs ⬝ₕ ys) ≐ append ⬝ₕ (rev ⬝ₕ ys) ⬝ₕ (rev ⬝ₕ xs)⟩)]

def resolve (s : Seq) : Check Nat := do
  if targets.any (fun (_,t) => t.same s) then throw "target presented as import"
  let i := imports.findIdx (·.same s)
  unless i < imports.length do throw "missing interpretation for import"
  return i + 1

end Hol2Lean.Reference
