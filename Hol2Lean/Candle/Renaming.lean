import Hol2Lean.Candle.Substitution

namespace Hol2Lean.Candle.Standard

/-- Substitutions whose replacements are all variables. -/
def Renaming (i : Bindings) := ∀ p ∈ i, ∃ n a, p.1 = Term.var n a

theorem Renaming.cons {i : Bindings} (h : Renaming i) (n a v) :
    Renaming ((.var n a,v)::i) :=
  fun p m => (List.mem_cons.mp m).elim
    (fun e => ⟨n,a,congrArg Prod.fst e⟩) (h p)

theorem Renaming.restricted {i : Bindings} (h : Renaming i) (v) : Renaming (restrict v i) :=
  fun p m => h p (List.mem_filter.mp m).1

theorem Renaming.value {i} (h : Renaming i) (n a) :
    ∃ x b, lookup (.var n a) (.var n a) i = .var x b :=
  (lookupMem (.var n a) (.var n a) i).elim (fun m => h _ m) (fun e => ⟨n,a,e⟩)

def depth : Term → Nat
  | .var .. | .const .. => 0
  | .comb x y => max (depth x) (depth y) + 1
  | .abs _ t => depth t + 1

theorem renamingDepth : ∀ t {i}, Renaming i → depth (vsubst i t) = depth t
  | .var n a, _, h =>
    (h.value n a).elim fun _ hx => hx.elim fun _ e => let same := congrArg depth e; same
  | .const .., _, _ => rfl
  | .comb f x, _, h =>
    congrArg Nat.succ (congr (congrArg Nat.max (renamingDepth f h)) (renamingDepth x h))
  | .abs v t, i, h =>
    let j := restrict v i
    let sub := h.restricted v
    if cap : captures v t j then
      let a := (destVar v).2
      let n := variant (vsubst j t) (destVar v).1 a
      let z := Term.var n a
      let e : vsubst i (.abs v t) = .abs z (vsubst ((z,v)::j) t) := ite_eq_left cap
      (congrArg depth e).trans (congrArg Nat.succ (renamingDepth t (sub.cons n a v)))
    else
      let e : vsubst i (.abs v t) = .abs v (vsubst j t) := ite_eq_right cap
      (congrArg depth e).trans (congrArg Nat.succ (renamingDepth t sub))

def rename (x y : MLString) (a : HolType) (t : Term) := vsubst [(.var y a,.var x a)] t

theorem renameDepth (x y a t) : depth (rename x y a t) = depth t :=
  let empty : Renaming [] := fun _ h => nomatch h
  renamingDepth t (empty.cons y a (.var x a))

theorem lookupSelf (v : Term) (i : Bindings) : lookup v v (restrict v i) = v :=
  (lookupMem v v (restrict v i)).elim
    (fun h => False.elim (of_decide_eq_true (List.mem_filter.mp h).2 rfl)) id

theorem lookupOther {s v : Term} (ne : s ≠ v) :
    ∀ i, lookup s s (restrict v i) = lookup s s i
  | [] => rfl
  | (x,y)::i =>
    if h : y = v then
      let no : y ≠ s := fun e => ne (e.symm.trans h)
      let skip : restrict v ((x,y)::i) = restrict v i := List.filter_cons_of_neg
        (fun e => of_decide_eq_true e h)
      let e : lookup s s ((x,y)::i) = lookup s s i := ite_eq_right no
      (congrArg (lookup s s) skip).trans ((lookupOther ne i).trans e.symm)
    else
      let keep : restrict v ((x,y)::i) = (x,y) :: restrict v i :=
        List.filter_cons_of_pos (decide_eq_true h)
      (congrArg (lookup s s) keep).trans
        (congrArg (fun z => if y = s then x else z) (lookupOther ne i))

/-- The possible sources of a free variable after a renaming. -/
def ImageOf (i : Bindings) (t w : Term) : Prop :=
  ∃ x a, freeIn (.var x a) t ∧ lookup (.var x a) (.var x a) i = w

private theorem absImage {i j : Bindings} {v z t w u : Term}
    (bound : lookup v v j = z)
    (other : ∀ s, s ≠ v → lookup s s j = lookup s s i)
    (fresh : ∀ x a, let s := Term.var x a; s ≠ v → freeIn s t → lookup s s i ≠ z)
    (ih : freeIn w u ↔ ImageOf j t w) :
    freeIn w (.abs z u) ↔ ImageOf i (.abs v t) w :=
  ⟨fun h => (ih.mp h.2).elim fun x hx => hx.elim fun a m =>
    let ne : Term.var x a ≠ v := fun e =>
      let eq := congrArg (fun s => lookup s s j) e
      h.1 (bound.symm.trans (eq.symm.trans m.2))
    ⟨x,a,⟨Ne.symm ne,m.1⟩,(other _ ne).symm.trans m.2⟩,
   fun h => h.elim fun x hx => hx.elim fun a m =>
    let ne := Ne.symm m.1.1
    ⟨fun e => fresh x a ne m.1.2 (m.2.trans e.symm),
     ih.mpr ⟨x,a,m.1.2,(other _ ne).trans m.2⟩⟩⟩

private theorem notCaptured {i : Bindings} {t v : Term} (self : freeIn v v)
    (no : captures v t (restrict v i) ≠ true) :
    ∀ s, s ≠ v → freeIn s t → lookup s s i ≠ v :=
  fun s ne f e =>
    (lookupMem s s i).elim (fun m =>
      let mem := List.mem_filter.mpr (And.intro m (decide_eq_true ne))
      let bad : freeIn v (lookup s s i) := Eq.mpr (congrArg (freeIn v) e) self
      no (List.any_eq_true.mpr ⟨_,mem,decide_eq_true (And.intro bad f)⟩))
      (fun eq => ne (eq.symm.trans e))

private theorem variableImage {n a w i} (h : Renaming i) :
    freeIn w (vsubst i (.var n a)) ↔ ImageOf i (.var n a) w :=
  (h.value n a).elim fun y hy => hy.elim fun b e =>
    let eq : vsubst i (.var n a) = .var y b := e
    ⟨fun f =>
       let r : Term.var y b = w := Eq.mp (congrArg (freeIn w) eq) f
       ⟨n,a,rfl,e.trans r⟩,
     fun f => f.elim fun _ hx => hx.elim fun _ m =>
       let r := congrArg (fun s => lookup s s i) (show Term.var n a = _ from m.1)
       Eq.mpr (congrArg (freeIn w) eq) (e.symm.trans (r.trans m.2))⟩

private theorem combImage {i f x w sf sx}
    (hf : freeIn w sf ↔ ImageOf i f w) (hx : freeIn w sx ↔ ImageOf i x w) :
    freeIn w (.comb sf sx) ↔ ImageOf i (.comb f x) w :=
  ⟨fun h => h.elim
    (fun h => (hf.mp h).elim fun n ha => ha.elim fun a m => ⟨n,a,.inl m.1,m.2⟩)
    (fun h => (hx.mp h).elim fun n ha => ha.elim fun a m => ⟨n,a,.inr m.1,m.2⟩),
   fun h => h.elim fun n ha => ha.elim fun a m =>
     m.1.elim (fun p => .inl (hf.mpr ⟨n,a,p,m.2⟩)) (fun p => .inr (hx.mpr ⟨n,a,p,m.2⟩))⟩

/-- A free variable of the result must come from a free variable of the
    input. Conversely no such occurrence can be captured by a binder. -/
theorem freeRename (y b) : ∀ {t a i}, HasType t a → Renaming i →
    (freeIn (.var y b) (vsubst i t) ↔ ImageOf i t (.var y b))
  | _, _, _, .var, h => variableImage h
  | _, _, _, .const, _ =>
    ⟨(fun m => nomatch m), fun h => h.elim fun _ hx => hx.elim fun _ m => nomatch m.1⟩
  | _, _, _, .comb hf hx, h =>
    combImage (freeRename y b hf h) (freeRename y b hx h)
  | _, _, i, @HasType.abs n a t _ ht, h =>
    let v := Term.var n a
    let j := restrict v i
    let sub := h.restricted v
    substAbs n a t i (fun s => freeIn (.var y b) s ↔ ImageOf i (.abs v t) (.var y b))
      (fun safe => absImage (lookupSelf v i) (fun _ ne => lookupOther ne i)
        (fun _ _ => notCaptured (v := v) rfl safe _) (freeRename y b ht sub))
      (fun m fresh =>
        let z := Term.var m a
        let hit : lookup v v ((z,v)::j) = z := ite_eq_left rfl
        let miss : ∀ s, s ≠ v → lookup s s ((z,v)::j) = lookup s s i :=
          fun s ne =>
            let e : lookup s s ((z,v)::j) = lookup s s j := ite_eq_right (Ne.symm ne)
            e.trans (lookupOther ne i)
        absImage hit miss
          (fun x c ne f e =>
            fresh ((freeRename m a ht sub).mpr ⟨x,c,f,(lookupOther ne i).trans e⟩))
          (freeRename y b ht (sub.cons m a v)))

end Hol2Lean.Candle.Standard
