import Hol2Lean.CakeML.Expressions

namespace Hol2Lean.CakeML.Ref
open Candle (MLString)

variable {g : TypeEnv} {d d' : Context} {n m : Nat}

theorem shiftClosed (k inc : Nat) : ∀ t, checkFree k [] t → shift k inc t = t :=
  tyInduct (P := fun t => checkFree k [] t → shift k inc t = t)
    (fun _ _ => by rw [shift])
    (fun _ => by simp [checkFree,shift]; omega)
    (fun ts ih i => by
      simp [checkFree,shift]
      exact fun free => (List.map_congr_left (g := id)
        (fun t ht => ih t ht (free t ht))).trans (List.map_id _))

/-- A larger binder count is harmless if all local lookups agree. -/
structure Extends (d d' : Context) : Prop where
  more : numTvs d ≤ numTvs d'
  same : ∀ x, localLookup x 0 d' = localLookup x 0 d

theorem Extends.name (w : Extends d d') (x k t) :
    Extends (.name x k t d) (.name x k t d') :=
  ⟨w.more,fun y => by simp only [localLookup,w.same]⟩

theorem Extends.opt (w : Extends d d') (x k t) :
    Extends (optBind x k t d) (optBind x k t d') :=
  match x with | none => w | some y => w.name y k t

theorem Extends.vars (w : Extends d d') : ∀ bs, Extends (bindVars 0 bs d) (bindVars 0 bs d')
  | [] => w
  | (x,t)::bs => (w.vars bs).name x 0 t

theorem Extends.lookup (w : Extends d d') (x : Name) : lookupVar x d' g = lookupVar x d g := by
  cases x <;> simp only [lookupVar,lookupE,w.same]

theorem localMask {hidden : MLString → Prop} (x : MLString) :
    ∀ inc, localLookup x inc (mask hidden d) = Lib.cond (hidden x) none (localLookup x inc d) := by
  induction d with
  | empty => simp [mask,localLookup,Lib.cond]
  | tvar n d ih => exact fun inc => ih (inc + n)
  | name y k t d ih =>
    intro inc
    unfold mask Lib.cond
    split <;> rename_i h
    · rw [ih,localLookup]
      unfold Lib.cond
      split <;> rename_i hx
      · rfl
      · rw [ite_eq_right (fun e : y = x => hx (e ▸ h))]
    · rw [localLookup,localLookup,ih]
      unfold Lib.cond
      by_cases e : y = x
      · subst y; simp [h]
      · simp [e]

theorem Extends.mask {hidden : MLString → Prop} (w : Extends d d') :
    Extends (CakeML.mask hidden d) (CakeML.mask hidden d') :=
  ⟨by simpa using w.more,fun x => by rw [localMask,localMask,w.same]⟩

mutual
  theorem Typed.weaken {g d d' e t} (h : Typed g d e t) (w : Extends d d') : Typed g d' e t :=
    match h with
    | .lit => .lit
    | .raise free e => .raise (freeMono w.more _ free) (e.weaken w)
    | .con free len es entry => .con (fun a ha => freeMono w.more a (free a ha)) len (es.weaken w) entry
    | .tuple es => .tuple (es.weaken w)
    | .log a b => .log (a.weaken w) (b.weaken w)
    | .ifE a b e => .ifE (a.weaken w) (b.weaken w) (e.weaken w)
    | .mat e ne rows => .mat (e.weaken w) ne (rows.weaken w)
    | .handle e ne rows => .handle (e.weaken w) ne (rows.weaken w)
    | .typed free names e => .typed free names (e.weaken w)
    | .located e => .located (e.weaken w)
    | .openE entry e => .openE entry (e.weaken w.mask)
    | .assert e s => .assert (e.weaken w) (shapeMono w.more _ _ s)
    | .var len free entry =>
      .var len (fun a ha => freeMono w.more a (free a ha)) ((w.lookup _).trans entry)
    | .fn free body => .fn (freeMono w.more _ free) (body.weaken (w.name _ _ _))
    | .app args op free => .app (args.weaken w) op (freeMono w.more _ free)
    | .letrec fs body => .letrec (fs.weaken (w.vars _)) (body.weaken (w.vars _))
    | .letE bound body => .letE (bound.weaken w) (body.weaken (w.opt _ _ _))

  theorem TypedRows.weaken {g d d' rows a t} (h : TypedRows g d rows a t) (w : Extends d d') :
      TypedRows g d' rows a t :=
    match h with
    | .nil => .nil
    | .cons nd p guard e rows =>
      .cons nd (p.mono w.more) (fun x hx => (guard x hx).weaken (w.vars _)) (e.weaken (w.vars _)) (rows.weaken w)

  theorem TypedFuns.weaken {g d d' fs bs} (h : TypedFuns g d fs bs) (w : Extends d d') :
      TypedFuns g d' fs bs :=
    match h with
    | .nil => .nil
    | .cons free body rest fresh =>
      .cons (freeMono w.more _ free) (body.weaken (w.name _ _ _)) (rest.weaken w) fresh

  theorem TypedList.weaken {g d d' es ts} (h : TypedList g d es ts) (w : Extends d d') : TypedList g d' es ts :=
    match h with
    | .nil => .nil
    | .cons e es => .cons (e.weaken w) (es.weaken w)
end

theorem lookupShift (x : MLString) (ok : okContext d) (z : numTvs d = 0) :
    ∀ i, localLookup x i d = localLookup x 0 d := by
  induction d <;> simp [numTvs,okContext,localLookup] at *
  case tvar k tail ih => simp [z.1, ih ok z.2]
  case name y k t tail ih =>
    have free : checkFree k [] t := by simpa [z] using ok.1
    simp [ih ok.2 z,shiftClosed k _ t free]

theorem bindMore (ok : okContext d) (z : numTvs d = 0) (n) : Extends d (bindTvar n d) :=
  ⟨by simp [z], fun x => by by_cases h : n = 0 <;> simp [bindTvar,h,localLookup,lookupShift x ok z]⟩

theorem weakenFunctions {fs bs} (w : Extends d d') (h : Functions expressions g d fs bs) :
    Functions expressions g d' fs bs := by
  induction h
  case cons free body _ fresh ih =>
    exact .cons (freeMono w.more _ free) (Typed.weaken body (w.name _ _ _)) ih fresh
  case nil => exact .nil

/-- Both premises of the general value weakening theorem are now proved
    for this syntax, including the recursive function environment. -/
def withWeakening : WithWeakening where
  toStatic := staticModel
  expansion := {
    expandE := fun _ _ _ _ _ _ n _ ok z h => Typed.weaken h ((bindMore ok z n).name _ _ _)
    expandFuns := fun _ _ bs _ n _ ok z h => weakenFunctions ((bindMore ok z n).vars bs) h
  }

end Hol2Lean.CakeML.Ref
