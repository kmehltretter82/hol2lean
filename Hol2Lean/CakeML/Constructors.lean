import Hol2Lean.CakeML.Evaluation

namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful

def hasExceptions (c : FMap Stamp (List A × List B × Nat)) : Prop :=
  flookup c (.exnStamp 0) = some ([],[],Texn_num) ∧
  flookup c (.exnStamp 1) = some ([],[],Texn_num) ∧
  flookup c (.exnStamp 2) = some ([],[],Texn_num) ∧
  flookup c (.exnStamp 3) = some ([],[],Texn_num)

def hasBooleans (c : FMap Stamp (List A × List B × Nat)) : Prop :=
  flookup c (.typeStamp (lit "True") 0 1) = some ([],[],Tbool_num) ∧
  flookup c (.typeStamp (lit "False") 0 0) = some ([],[],Tbool_num) ∧
  ∀ x pos, (x,pos) ≠ (lit "True",1) ∧ (x,pos) ≠ (lit "False",0) →
    flookup c (.typeStamp x 0 pos) = none

def hasLists (c : Ctors) : Prop :=
  flookup c (.typeStamp (lit "[]") 1 0) = some ([lit "'a"],[],Tlist_num) ∧
  flookup c (.typeStamp (lit "::") 1 1) =
    some ([lit "'a"],[.var (lit "'a"), Tlist (.var (lit "'a"))],Tlist_num) ∧
  ∀ x pos, (x,pos) ≠ (lit "::",1) ∧ (x,pos) ≠ (lit "[]",0) →
    flookup c (.typeStamp x 1 pos) = none

def good (c : Ctors) := ctOK c ∧ hasBooleans c ∧ hasExceptions c ∧ hasLists c

end Hol2Lean.CakeML.Ref
