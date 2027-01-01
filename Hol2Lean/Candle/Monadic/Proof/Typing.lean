import Hol2Lean.Candle.Monadic.Proof.Model

/- Work directly over the generated syntax, context, kernel state and operations. -/

namespace Hol2Lean.Candle.Monadic.Proof
open Faithful
open Synth (H_term H_type H_update h_has_type h_typeof
  h_updates h_extends h_init_ctxt h_types_of_upd h_consts_of_upd h_TYPE_SUBST)

abbrev Ctx := List H_update
noncomputable def tys (c : Ctx) := (c.map h_types_of_upd).flatten
noncomputable def tms (c : Ctx) := (c.map h_consts_of_upd).flatten
noncomputable def sigOf (c : Ctx) := (alistToFmap (tys c), alistToFmap (tms c))

/-- Each new declaration is fresh. Thus prepending any of the five
    updates preserves the first binding of every old name. -/
private def Preserves (xs ys : List (MLString × α)) :=
  ∀ n a, firstBinding xs n a → firstBinding ys n a

private theorem keep {xs ys : List (MLString × α)} {p : MLString × α}
    (fresh : ¬holds p.1 (fdom (alistToFmap xs))) (rest : Preserves xs ys) :
    Preserves xs (p :: ys) :=
  fun _ a h => .inr ⟨fun e => fresh ⟨a, e ▸ h⟩, rest _ _ h⟩

private theorem keepSpec (xs : List (MLString × H_type)) : ∀ ws : List (MLString × H_term),
    (∀ n ∈ ws.map Prod.fst, ¬holds n (fdom (alistToFmap xs))) →
    Preserves xs (ws.map (fun p => (p.1, h_typeof p.2)) ++ xs)
  | [], _ => fun _ _ h => h
  | (n,t)::ws, fresh =>
    keep (p := (n,h_typeof t)) (fresh n List.mem_cons_self)
      (keepSpec xs ws (fun k m => fresh k (.tail _ m)))

private theorem bindings {u c} (h : h_updates u c) :
    Preserves (tys c) (tys (u::c)) ∧ Preserves (tms c) (tms (u::c)) :=
  match (Synth.Syntax.updates_cases u c).mp h with
  | .inl ⟨_,e,_⟩ => e.symm ▸ ⟨fun _ _ h => h, fun _ _ h => h⟩
  | .inr (.inl ⟨_,_,e,fresh,_⟩) =>
    e.symm ▸ ⟨fun _ _ h => h, keep fresh (fun _ _ h => h)⟩
  | .inr (.inr (.inl ⟨ws,_,e,_,_,_,fresh,_⟩)) =>
    e.symm ▸ ⟨fun _ _ h => h, keepSpec _ ws fresh⟩
  | .inr (.inr (.inr (.inl ⟨_,_,e,fresh⟩))) =>
    e.symm ▸ ⟨keep fresh (fun _ _ h => h), fun _ _ h => h⟩
  | .inr (.inr (.inr (.inr ⟨_,_,_,_,_,e,_,_,ty,abs,rep,_⟩))) =>
    e.symm ▸ ⟨keep ty (fun _ _ h => h), keep abs (keep rep (fun _ _ h => h))⟩

private theorem preserveLookup {xs ys : List (MLString × α)} (p : Preserves xs ys)
    {k a} (h : flookup (alistToFmap xs) k = some a) :
    flookup (alistToFmap ys) k = some a :=
  (flookup_eq _ _ _).mpr (p _ _ ((flookup_eq _ _ _).mp h))

private theorem preserveStd {c d} (h : h_extends c d) :
    Synth.h_is_std_sig (sigOf d) → Synth.h_is_std_sig (sigOf c) :=
  match h with
  | .refl => id
  | .head ⟨_,rfl,step⟩ tail => fun hd =>
    let k := preserveStd tail hd
    let p := bindings step
    ⟨preserveLookup p.1 k.1, preserveLookup p.1 k.2.1, preserveLookup p.2 k.2.2⟩

private theorem initStd : Synth.h_is_std_sig (sigOf h_init_ctxt) :=
  ⟨(flookup_eq _ _ _).mpr (.inr ⟨show lit "fun" ≠ lit "bool" from by decide, .inl ⟨rfl,rfl⟩⟩),
   (flookup_eq _ _ _).mpr (.inl ⟨rfl,rfl⟩), (flookup_eq _ _ _).mpr (.inl ⟨rfl,rfl⟩)⟩

theorem standardSig {c} (h : h_CONTEXT c) : Synth.h_is_std_sig (sigOf c) :=
  preserveStd h initStd

/-- All three computations give the assigned type. No state invariant is
    needed for this part. -/
private def Computes (t : H_term) (a : H_type) :=
  h_typeof t = a ∧ h_term_type t = a ∧ ∀ s, h_type_of t s = (.success a,s)

private theorem inspect {t a} (typed : h_has_type t a) : Computes t a :=
  typed Computes
    ⟨fun n a => ⟨rfl, by rw [h_term_type], fun s => by rw [h_type_of]; rfl⟩,
     fun n a => ⟨rfl, by rw [h_term_type], fun s => by rw [h_type_of]; rfl⟩,
     fun d r f x ih =>
       ⟨congrArg Synth.h_codomain ih.1.1,
        by rw [h_term_type, ih.1.2.1]; simp [Synth.h_type_CASE, nameCase, listCase, letIn, cond],
        fun s => by rw [h_type_of, bindSuccess (op := h_type_of f) (ih.1.2.2 s)]; rfl⟩,
     fun d n r b ih =>
       ⟨congrArg (h_mk_fun_ty d) ih.1,
        by rw [h_term_type, ih.2.1]; rfl,
        fun s => by rw [h_type_of, Synth.h_term_CASE, bindSuccess (op := h_type_of b) (ih.2.2 s)]; rfl⟩⟩

private theorem appOK {c n args} :
    h_TYPE c (.Tyapp n args) = (flookup (sigOf c).1 n = some args.length ∧ every (h_TYPE c) args) :=
  Synth.Syntax.type_ok_def.2 _ _ _

private theorem codOK {c} : ∀ {a}, h_TYPE c a → h_TYPE c (Synth.h_codomain a)
  | .Tyvar _, h | .Tyapp _ [], h | .Tyapp _ [_], h => h
  | .Tyapp _ (_::b::_), h => (appOK.mp h).2 b (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem arrowOK {c a b} (std : Synth.h_is_std_sig (sigOf c)) (ha : h_TYPE c a)
    (hb : h_TYPE c b) : h_TYPE c (h_mk_fun_ty a b) :=
  appOK.mpr ⟨std.1, fun _ hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ ha)
    (fun hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hb) (fun h => nomatch h))⟩

/-- Recover both the typing derivation and the validity of the assigned
    type. In the application case the source supplies a typing witness. -/
private theorem typing {c} (std : Synth.h_is_std_sig (sigOf c)) :
    ∀ t, h_TERM c t → h_has_type t (h_typeof t) ∧ h_TYPE c (h_typeof t)
  | .Var n a, h => ⟨Synth.Syntax.has_type_rules.1 n a, h⟩
  | .Const n a, h => ⟨Synth.Syntax.has_type_rules.2.1 n a,
      (Synth.Syntax.term_ok_def.2.1 (sigOf c) n a |>.mp h).elim fun _ k => k.2.1⟩
  | .Comb f x, h =>
    let k := (Synth.Syntax.term_ok_def.2.2.1 (sigOf c) f x).mp h
    ⟨k.2.2.elim (fun _ z => (inspect z).1.symm ▸ z), codOK (typing std f k.1).2⟩
  | .Abs v b, h =>
    (Synth.Syntax.term_ok_def.2.2.2 (sigOf c) v b |>.mp h).elim fun n k =>
    k.elim fun a i =>
      let ih := typing std b i.2.2
      i.1.symm ▸ And.intro (Synth.Syntax.has_type_rules.2.2.2 a n _ b ih.1) (arrowOK std i.2.1 ih.2)

/-- The total inspector agrees with the type used by the syntax. -/
theorem termTypeOk (c : Ctx) (t : H_term) (h : h_CONTEXT c ∧ h_TERM c t) :
    h_term_type t = h_typeof t ∧ h_TYPE c (h_term_type t) :=
  let ht := typing (standardSig h.1) t h.2
  let e := (inspect ht.1).2.1
  ⟨e, e.symm ▸ ht.2⟩

theorem typeOfOk (c : Ctx) (s : H_hol_refs) (t : H_term) (h : h_TERM c t ∧ h_STATE c s) :
    h_type_of t s = (.success (h_term_type t), s) :=
  let ht := inspect (typing (standardSig h.2.2.1) t h.1).1
  (ht.2.2 s).trans (congrArg (fun a => (Exc.success a,s)) ht.2.1.symm)

theorem typeOfHasType (c : Ctx) (t : H_term) (s : H_hol_refs) (a : H_type) (s' : H_hol_refs)
    (h : h_STATE c s ∧ h_TERM c t ∧ h_type_of t s = (.success a,s')) :
    h_has_type t a ∧ h_typeof t = a :=
  let ht := (typing (standardSig h.1.2.1) t h.2.1).1
  let e := Exc.success.inj (congrArg Prod.fst (((inspect ht).2.2 s).symm.trans h.2.2))
  ⟨e ▸ ht, e⟩

private noncomputable def eqTy (a : H_type) := h_mk_fun_ty a (h_mk_fun_ty a h_bool_ty)
private noncomputable def equals (a : H_type) := H_term.Const (lit "=") (eqTy a)

/-- Instantiate the declared scheme A → A → bool at the common type. -/
private theorem eqInstance (a : H_type) :
    eqTy a = h_TYPE_SUBST [(a, .Tyvar (lit "A"))] (eqTy (.Tyvar (lit "A"))) := by
  simp [eqTy, h_mk_fun_ty, h_bool_ty, h_TYPE_SUBST, revAssocd]

private theorem eqOK {c a} (std : Synth.h_is_std_sig (sigOf c)) (ha : h_TYPE c a) :
    h_TERM c (equals a) :=
  let hb : h_TYPE c h_bool_ty := appOK.mpr ⟨std.2.1, fun _ h => nomatch h⟩
  (Synth.Syntax.term_ok_def.2.1 (sigOf c) (lit "=") (eqTy a)).mpr
    ⟨_, std.2.2, arrowOK std ha (arrowOK std ha hb), _, eqInstance a⟩

private theorem eqTerm {c x y} (std : Synth.h_is_std_sig (sigOf c))
    (hx : h_TERM c x) (hy : h_TERM c y) (e : h_typeof x = h_typeof y) :
    h_TERM c (Synth.h_equation x y) :=
  let tx := typing std x hx
  let ty := typing std y hy
  let a := h_typeof x
  let yTyped : h_has_type y (h_typeof x) := e.symm ▸ ty.1
  let typed : h_has_type (.Comb (equals a) x) (h_mk_fun_ty a h_bool_ty) :=
    Synth.Syntax.has_type_rules.2.2.1 a _ _ _ ⟨Synth.Syntax.has_type_rules.2.1 _ _, tx.1⟩
  let ok : h_TERM c (.Comb (equals a) x) := ⟨eqOK std tx.2, hx, _, typed⟩
  ⟨ok, hy, h_bool_ty, Synth.Syntax.has_type_rules.2.2.1 a _ _ _ ⟨typed, yTyped⟩⟩

private theorem safeRun {c x s} (hx : h_TERM c x) (hs : h_STATE c s) (y : H_term) :
    h_safe_mk_eq x y s = (.success (Synth.h_equation x y), s) :=
  let ht := (typeOfOk c s x ⟨hx,hs⟩).trans
    (congrArg (fun a => (Exc.success a,s)) (termTypeOk c x ⟨hs.2.1,hx⟩).1)
  bindSuccess (op := h_type_of x) ht
    (fun a => stExReturn (H_term.Comb (.Comb (equals a) x) y))

theorem safeMkEqOk (x y : H_term) (s : H_hol_refs) (r : Exc H_term H_hol_exn)
    (s' : H_hol_refs) (c : Ctx) (run : h_safe_mk_eq x y s = (r,s'))
    (h : h_TERM c x ∧ h_TERM c y ∧ h_STATE c s) (e : h_typeof x = h_typeof y) :
    s' = s ∧ (∀ t, r ≠ .failure t) ∧ ∀ t, r = .success t →
      t = .Comb (.Comb (equals (h_term_type x)) x) y ∧ h_TERM c t :=
  let hr := run.symm.trans (safeRun h.1 h.2.2 y)
  let result := congrArg Prod.fst hr
  ⟨congrArg Prod.snd hr, (fun _ hf => nomatch hf.symm.trans result), fun _ ht =>
    let eq := Exc.success.inj (ht.symm.trans result)
    let ctx := h.2.2.2.1
    ⟨eq.trans (congrArg (fun a => H_term.Comb (.Comb (equals a) x) y)
        (termTypeOk c x ⟨ctx,h.1⟩).1.symm),
      eq.symm ▸ eqTerm (standardSig ctx) h.1 h.2.1 e⟩⟩

/-- Running generated REFL on a valid input returns the intended equation
    with no hypotheses, leaves the entire state intact and produces a valid term. -/
theorem reflResult {c t s} (ht : h_TERM c t) (hs : h_STATE c s) :
    h_REFL t s = (.success (.Sequent [] (Synth.h_equation t t)), s) ∧
    h_TERM c (Synth.h_equation t t) :=
  let run := safeRun ht hs t
  let spec := safeMkEqOk t t s _ s c run ⟨ht, ht, hs⟩ rfl
  ⟨bindSuccess (op := h_safe_mk_eq t t) run (fun e => stExReturn (H_thm.Sequent [] e)),
   (spec.2.2 _ rfl).2⟩

noncomputable def theoryOf (c : Ctx) :=
  (sigOf c, listSet (c.map fun u => Synth.h_axexts_of_upd u ++ Synth.h_conexts_of_upd u).flatten)

/-- Derivability still needs preservation of theory validity under context
    extension. The standard signature alone suffices for the typing results. -/
theorem reflDerivable {c t s r s'} (ok : Synth.h_theory_ok (theoryOf c))
    (ht : h_TERM c t) (hs : h_STATE c s) (run : h_REFL t s = (r, s')) :
    s' = s ∧ ∀ th, r = .success th → h_THM c th :=
  let e := run.symm.trans (reflResult ht hs).1
  ⟨congrArg Prod.snd e, fun _ h =>
    let eq := Exc.success.inj (h.symm.trans (congrArg Prod.fst e))
    eq.symm ▸ (show h_THM c (.Sequent [] (Synth.h_equation t t)) from
      Synth.Syntax.proves_REFL t (theoryOf c) ⟨ok,ht⟩)⟩

end Hol2Lean.Candle.Monadic.Proof
