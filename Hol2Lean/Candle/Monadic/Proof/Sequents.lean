import Hol2Lean.Candle.Monadic.Model
import Hol2Lean.Candle.Monadic.Proof.Inst

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_has_type h_typeof h_term_ok h_type_ok h_proves h_theory_ok
  h_VSUBST h_equation h_TERM_UNION h_TERM_REMOVE h_TERM_IMAGE h_ACONV)

abbrev Thy := Sig × (H_term → Prop)
def Valid (s : Sig) (t : H_term) := Formula (readSig s) (readTerm t)

theorem Valid.ok {s t} (h : Valid s t) : h_term_ok s t := (readOk s t).mpr h.1
theorem Valid.bool {s t} (h : Valid s t) : h_has_type t h_bool_ty :=
  (writeReadTerm t) ▸ writeHas h.2

theorem validOf {s t} (ok : h_term_ok s t) (ht : h_has_type t h_bool_ty) : Valid s t :=
  ⟨(readOk s t).mp ok, readHas ht⟩

private def SameTypes (e : Env) := ∀ p ∈ e, h_typeof p.1 = h_typeof p.2

private theorem alphaTypes (s t : H_term) :
    ∀ {e}, alphaPair e (s,t) → SameTypes e → h_typeof s = h_typeof t
  | [], h, _ => congrArg h_typeof h
  | _::_, h, hs => h.elim
      (fun he => hs (s,t) (he.symm ▸ List.mem_cons_self))
      (fun h => alphaTypes s t h.2.2 (fun p hp => hs p (List.mem_cons_of_mem _ hp)))

theorem alphaType {s t} (h : h_ACONV s t) : typeof (readTerm s) = typeof (readTerm t) :=
  let step := h (fun e p => SameTypes e → h_typeof p.1 = h_typeof p.2)
    ⟨fun _ _ _ _ _ k => alphaTypes _ _ k,
     fun _ _ _ _ => rfl,
     fun _ _ _ _ _ k hs => congrArg Synth.h_codomain (k.1 hs),
     fun _ x y _ _ k hs =>
       let e : h_typeof x = h_typeof y :=
         k.2 fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ k.1) (hs _)
       let both := congr (congrArg h_mk_fun_ty k.1) e
       both⟩
  (readTypeof s).symm.trans ((congrArg readType (step (fun _ m => nomatch m))).trans (readTypeof t))

private theorem cons {P : H_term → Prop} {x xs} (h : P x) (t : every P xs) :
    every P (x::xs) := fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ h) (t _)
private theorem tail {P : H_term → Prop} {x xs} (h : every P (x::xs)) : every P xs :=
  fun _ m => h _ (.tail _ m)

private theorem either {P : H_term → Prop} {x y} (p : Prop) (l : every P x) (r : every P y) :
    every P (Lib.cond p x y) := by
  by_cases h : p <;> simp only [Lib.cond, h, ite_true, ite_false] <;> assumption

theorem unionEvery {P} : ∀ l r, every P l → every P r → every P (h_TERM_UNION l r)
  | [], _, _, hr => by rw [h_TERM_UNION]; exact hr
  | _::_, [], hl, _ => by rw [h_TERM_UNION]; exact hl
  | a::l, b::r, hl, hr => by
    rw [h_TERM_UNION]
    exact either _ (cons (hl a List.mem_cons_self) (unionEvery l r (tail hl) (tail hr)))
      (either _ (cons (hl a List.mem_cons_self) (unionEvery l _ (tail hl) hr))
        (cons (hr b List.mem_cons_self) (unionEvery _ r hl (tail hr))))
termination_by l r => l.length + r.length

private theorem remove {P} (x) : ∀ l, every P l → every P (h_TERM_REMOVE x l)
  | [], h => by rw [h_TERM_REMOVE]; exact h
  | y::l, h => by
    rw [h_TERM_REMOVE]
    exact either _ (cons (h y List.mem_cons_self) (remove x l (tail h))) (either _ (tail h) h)

private theorem image {s} {f} (step : ∀ t, Valid s t → Valid s (f t)) :
    ∀ l, every (Valid s) l → every (Valid s) (h_TERM_IMAGE f l)
  | [], h => by rw [h_TERM_IMAGE]; exact h
  | x::l, h => by
    rw [h_TERM_IMAGE]
    exact unionEvery [f x] _ (cons (step x (h _ List.mem_cons_self)) (fun _ m => nomatch m))
      (image step l (tail h))

def GoodEnv (s : Sig) (i : Env) :=
  ∀ x y, (y,x) ∈ i → ∃ n a, x = H_term.Var n a ∧ h_has_type y a ∧ h_term_ok s y

theorem goodEnv {s i} (good : GoodEnv s i) : Good (readSig s) (pairs readTerm i) :=
  fun _ u m =>
    (List.mem_map.mp m).elim fun p k => (good _ _ k.1).elim fun n l => l.elim fun a z =>
      let eq : readTerm p.1 = u := congrArg Prod.fst k.2
      ⟨n,readType a, (congrArg Prod.snd k.2).symm.trans (congrArg readTerm z.1),
       eq ▸ readHas z.2.1, eq ▸ (readOk _ _).mp z.2.2⟩

theorem substValid {s i} (good : GoodEnv s i) (t) (h : Valid s t) : Valid s (h_VSUBST i t) :=
  Eq.mpr (congrArg (Formula (readSig s)) (readVsubst h.ok i)) (substTyped h.2 h.1 (goodEnv good))

theorem goodTypes {s : Sig} {i : List (H_type × H_type)}
    (good : every (h_type_ok s.1) (i.map Prod.fst)) : GoodTypes (readSig s).1 (pairs readType i) :=
  fun _ m => (List.mem_map.mp m).elim fun _ k => (List.mem_map.mp k.1).elim fun p l =>
    let e : readType p.1 = _ := (congrArg Prod.fst l.2).trans k.2
    e ▸ (readTypeOk _ _).mp (good p.1 (List.mem_map.mpr ⟨p,l.1,rfl⟩))

theorem instValid {s} {i : List (H_type × H_type)} (std : Synth.h_is_std_sig s)
    (good : every (h_type_ok s.1) (i.map Prod.fst)) (t) (h : Valid s t) :
    Valid s (Synth.h_INST i t) :=
  Eq.mpr (congrArg (Formula (readSig s)) (readInst std h.ok i)) (instTyped (goodTypes good) h)

theorem parts {s x y} (h : Valid s (h_equation x y)) :
    Typed (readSig s) (readTerm x) (typeof (readTerm x)) ∧
    Typed (readSig s) (readTerm y) (typeof (readTerm x)) :=
  operands (Eq.mp (congrArg (Formula (readSig s)) (readEquation x y)) h)

theorem makeEq {s : Sig} {x y a} (std : Synth.h_is_std_sig s)
    (hx : Typed (readSig s) (readTerm x) a) (hy : Typed (readSig s) (readTerm y) a) :
    Valid s (h_equation x y) :=
  Eq.mpr (congrArg (Formula (readSig s)) (readEquation x y)) (Typed.equation (readStd std) hx hy)

private theorem applyEq {s l r x y} (std : Synth.h_is_std_sig s)
    (hf : Valid s (h_equation l r)) (hx : Valid s (h_equation x y))
    (wt : Synth.h_welltyped (.Comb l x)) : Valid s (h_equation (.Comb l x) (.Comb r y)) :=
  let f := parts hf
  let v := parts hx
  let typed := readWell.mp wt
  typed.elim fun b ht =>
    let app : Typed (readSig s) (.comb (readTerm l) (readTerm x)) b :=
      ⟨.comb f.1.1 v.1.1 typed, ht⟩
    app.parts.elim fun a p =>
      let g : Typed (readSig s) (readTerm r) (funTy a b) := p.1.type ▸ f.2
      let z : Typed (readSig s) (readTerm y) a := p.2.type ▸ v.2
      makeEq std app (g.comb z)

def SequentTyped (j : Thy × List H_term) (c : H_term) :=
  h_theory_ok j.1 ∧ Valid j.1.1 c ∧ every (Valid j.1.1) j.2

/- The ten rules preserve the typing of the conclusion and of every
   hypothesis. Hypothesis order is immaterial here. -/

private theorem noHyps {s} : every (Valid s) [] := fun _ m => nomatch m

theorem absTyped {thy l x y a n} (ty : h_type_ok thy.1.1 a) (h : SequentTyped (thy,l) (h_equation x y)) :
    SequentTyped (thy,l) (h_equation (.Abs (.Var n a) x) (.Abs (.Var n a) y)) :=
  let e := parts h.2.1
  let ha := (readTypeOk _ a).mp ty
  ⟨h.1, makeEq h.1.2.2 (e.1.abs n ha) (e.2.abs n ha), h.2.2⟩

theorem assumeTyped {thy : Thy} {p} (ok : h_theory_ok thy) (bool : h_has_type p h_bool_ty) (term : h_term_ok thy.1 p) :
    SequentTyped (thy,[p]) p :=
  ⟨ok,validOf term bool,cons (validOf term bool) noHyps⟩

theorem betaTyped {thy : Thy} {t a n} (ok : h_theory_ok thy) (ty : h_type_ok thy.1.1 a) (term : h_term_ok thy.1 t) :
    SequentTyped (thy,[]) (h_equation (.Comb (.Abs (.Var n a) t) (.Var n a)) t) :=
  let std := ok.2.2
  let ha := (readTypeOk _ a).mp ty
  let ht := (readOk thy.1 t).mp term
  let body : Typed (readSig thy.1) (readTerm t) _ := ⟨ht,(ht.inspect (readStd std)).1⟩
  ⟨ok,makeEq std ((body.abs n ha).comb (x := .var n _) ⟨.var ha,.var⟩) body,noHyps⟩

theorem deductTyped {thy l r c d} (h : SequentTyped (thy,l) c) (k : SequentTyped (thy,r) d) :
    SequentTyped (thy,h_TERM_UNION (h_TERM_REMOVE d l) (h_TERM_REMOVE c r)) (h_equation c d) :=
  ⟨h.1,makeEq h.1.2.2 h.2.1 k.2.1,unionEvery _ _ (remove d l h.2.2) (remove c r k.2.2)⟩

theorem eqMpTyped {thy l r p p' q} (h : SequentTyped (thy,l) (h_equation p q)) (k : SequentTyped (thy,r) p')
    (same : h_ACONV p p') : SequentTyped (thy,h_TERM_UNION l r) q :=
  let eq := (alphaType same).trans (Typed.type k.2.1)
  ⟨h.1, Eq.mp (congrArg (Typed (readSig thy.1) (readTerm q)) eq) (parts h.2.1).2, unionEvery l r h.2.2 k.2.2⟩

theorem substTypedRule {thy l c} {e : Env} (good : GoodEnv thy.1 e) (h : SequentTyped (thy,l) c) :
    SequentTyped (thy,h_TERM_IMAGE (h_VSUBST e) l) (h_VSUBST e c) :=
  let step := substValid (s := thy.1) good
  ⟨h.1,step _ h.2.1,image step l h.2.2⟩

theorem instTypedRule {thy l c} {i : List (H_type × H_type)} (good : every (h_type_ok thy.1.1) (i.map Prod.fst))
    (h : SequentTyped (thy,l) c) : SequentTyped (thy,h_TERM_IMAGE (Synth.h_INST i) l) (Synth.h_INST i c) :=
  let step := instValid (s := thy.1) h.1.2.2 good
  ⟨h.1,step _ h.2.1,image step l h.2.2⟩

theorem combTyped {thy l r f g x y} (h : SequentTyped (thy,l) (h_equation f g)) (k : SequentTyped (thy,r) (h_equation x y))
    (wt : Synth.h_welltyped (.Comb f x)) :
    SequentTyped (thy,h_TERM_UNION l r) (h_equation (.Comb f x) (.Comb g y)) :=
  ⟨h.1,applyEq h.1.2.2 h.2.1 k.2.1 wt,unionEvery l r h.2.2 k.2.2⟩

theorem reflTyped {thy : Thy} {t} (ok : h_theory_ok thy) (term : h_term_ok thy.1 t) :
    SequentTyped (thy,[]) (h_equation t t) :=
  let ht := (readOk thy.1 t).mp term
  let body : Typed (readSig thy.1) (readTerm t) _ := ⟨ht,(ht.inspect (readStd ok.2.2)).1⟩
  ⟨ok,makeEq ok.2.2 body body,noHyps⟩

theorem sequentTyped {j t} (h : h_proves j t) : SequentTyped j t :=
  h SequentTyped
    ⟨fun _ _ _ _ _ _ k => absTyped k.2.1 k.2.2, fun _ _ k => assumeTyped k.1 k.2.1 k.2.2,
     fun _ _ _ _ k => betaTyped k.1 k.2.1 k.2.2, fun _ _ _ _ _ k => deductTyped k.1 k.2,
     fun _ _ _ _ _ _ k => eqMpTyped k.1 k.2.1 k.2.2, fun _ _ _ _ k => substTypedRule k.1 k.2,
     fun _ _ _ _ k => instTypedRule k.1 k.2, fun _ _ _ _ _ _ _ k => combTyped k.1 k.2.1 k.2.2,
     fun _ _ k => reflTyped k.1 k.2,
     fun p _ k =>
       let v := k.1.2.1 p k.2
       ⟨k.1,validOf v.1 v.2,noHyps⟩⟩

end Hol2Lean.Candle.Monadic.Proof
