import Hol2Lean.Candle.Monadic.Proof

/- Proof sessions. A caller sends a list of kernel calls and refers to earlier
   theorems by position. The session owns the theorems, so a caller cannot
   present a sequent that the kernel did not return. -/
namespace Hol2Lean.Candle.Monadic.Session
open Hol2Lean.Candle.Monadic.Proof Lib
open Synth (H_term H_type H_update h_extends h_updates)

/-- The position of an earlier theorem. -/
abbrev Ref := Nat

/-- The thirteen inference rules and the six theory updates. -/
inductive Call
  | refl (t : H_term) | assume (t : H_term) | beta (t : H_term) | sym (p : Ref)
  | trans (p q : Ref) | app (p q : Ref) | eqMp (p q : Ref) | deduct (p q : Ref) | discharge (p q : Ref)
  | abs (v : H_term) (p : Ref) | alpha (p : Ref) (l : List H_term) (t : H_term)
  | inst (i : List (H_term × H_term)) (p : Ref) | instType (i : List (H_type × H_type)) (p : Ref)
  | newType (n : MLString) (arity : Nat) | newConstant (n : MLString) (a : H_type)
  | newAxiom (t : H_term) | specify (p : Ref) | define (t : H_term)
  | defineType (n abs rep : MLString) (p : Ref)

/-- Why a call stopped the session. -/
inductive Problem
  | unknown (p : Ref) | invalid | raised (e : H_hol_exn)

structure Session where
  theorems : List H_thm
  state : H_hol_refs

noncomputable def Session.context (S : Session) : Ctx := h_the_context S.state

/-- A call reads the state and returns the theorems it adds. -/
abbrev Act := H_hol_refs → Exc (List H_thm) Problem × H_hol_refs

def fetch (l : List H_thm) (p : Ref) (k : H_thm → Act) : Act := match l[p]? with
  | some t => k t
  | none => fun s => (.failure (.unknown p),s)

/-- Reject an input that is not well formed in the current context. -/
noncomputable def check (P : Ctx → Prop) (k : Act) : Act := fun s =>
  cond (P (h_the_context s)) (k s) (.failure .invalid,s)

def call (m : M H_hol_refs α H_hol_exn) (out : α → List H_thm) : Act := fun s => match m s with
  | (.success a,t) => (.success (out a),t)
  | (.failure e,t) => (.failure (.raised e),t)

def single (t : H_thm) : List H_thm := [t]
def nothing (_ : Unit) : List H_thm := []
def pair (p : H_thm × H_thm) : List H_thm := [p.1,p.2]

noncomputable def Call.act (l : List H_thm) : Call → Act
  | .refl t => check (h_TERM · t) (call (h_REFL t) single)
  | .assume t => check (h_TERM · t) (call (h_ASSUME t) single)
  | .beta t => check (h_TERM · t) (call (h_BETA t) single)
  | .sym p => fetch l p fun a => call (h_SYM a) single
  | .trans p q => fetch l p fun a => fetch l q fun b => call (h_TRANS a b) single
  | .app p q => fetch l p fun a => fetch l q fun b => call (h_MK_COMB (a,b)) single
  | .eqMp p q => fetch l p fun a => fetch l q fun b => call (h_EQ_MP a b) single
  | .deduct p q => fetch l p fun a => fetch l q fun b => call (h_DEDUCT_ANTISYM_RULE a b) single
  | .discharge p q => fetch l p fun a => fetch l q fun b => call (h_PROVE_HYP a b) single
  | .abs v p => fetch l p fun a => check (h_TERM · v) (call (h_ABS v a) single)
  | .alpha p h t => fetch l p fun a =>
      check (fun c => every (h_TERM c) h ∧ h_TERM c t) (call (h_ALPHA_THM a (h,t)) single)
  | .inst i p => fetch l p fun a => check (Terms · i) (call (h_INST i a) single)
  | .instType i p => fetch l p fun a => check (Types · i) (call (h_INST_TYPE i a) single)
  | .newType n k => call (h_new_type (n,k)) nothing
  | .newConstant n a => check (h_TYPE · a) (call (h_new_constant (n,a)) nothing)
  | .newAxiom t => check (h_TERM · t) (call (h_new_axiom t) single)
  | .specify p => fetch l p fun a => call (h_new_specification a) single
  | .define t => check (h_TERM · t) (call (h_new_basic_definition t) single)
  | .defineType n f g p => fetch l p fun a => call (h_new_basic_type_definition (n,f,g,a)) pair

/-- Run one call. The state is whatever the kernel leaves, also on failure. -/
noncomputable def step (S : Session) (x : Call) : Session × Option Problem :=
  match x.act S.theorems S.state with
  | (.success new,t) => (⟨S.theorems ++ new,t⟩,none)
  | (.failure e,t) => (⟨S.theorems,t⟩,some e)

/-- Run calls in order. Stop at the first failure and report its position. -/
noncomputable def run (S : Session) : List Call → Session × Option (Nat × Problem)
  | [] => (S,none)
  | x::l => match step S x with
    | (T,some e) => (T,some (0,e))
    | (T,none) => ((run T l).1,(run T l).2.map fun (n,e) => (n + 1,e))

/- What holds of a session, and how one call may change it. -/

/-- The kernel state is well formed and every theorem is derivable now. -/
structure Valid (S : Session) : Prop where
  state : h_STATE S.context S.state
  sound : ∀ t ∈ S.theorems, h_THM S.context t

def oracle : H_hol_refs → Nat → Prop | .hol_refs _ _ _ _ o => o

/-- The axioms that a call may add to the theory. -/
def Call.axioms : Call → List H_term
  | .newAxiom t => [t]
  | _ => []

/-- T continues S. Theorems keep their positions, the theory only grows and
    its new axioms are exactly those listed. -/
structure Continues (S T : Session) (axs : List H_term) : Prop where
  theorems : ∃ new, T.theorems = S.theorems ++ new
  context : h_extends T.context S.context
  oracle : oracle T.state = oracle S.state
  axioms : assumptions T.context = axs ++ assumptions S.context

private def Fine (c : Ctx) (s : H_hol_refs) (axs : List H_term) (m : Act) : Prop :=
  (∃ e, m s = (.failure e,s)) ∨ ∃ new t, m s = (.success new,t) ∧ h_STATE (h_the_context t) t ∧
    h_extends (h_the_context t) c ∧ (∀ x ∈ new, h_THM (h_the_context t) x) ∧
    (∀ x, h_THM c x → h_THM (h_the_context t) x) ∧ oracle t = oracle s ∧
    assumptions (h_the_context t) = axs ++ assumptions c

section
variable {c : Ctx} {s : H_hol_refs}

private theorem fetched {l p axs k} (hl : ∀ t ∈ l, h_THM c t) (h : ∀ t, h_THM c t → Fine c s axs (k t)) :
    Fine c s axs (fetch l p k) := by
  unfold fetch
  split
  · rename_i t e; exact h t (hl t (List.mem_of_getElem? e))
  · exact .inl ⟨_,rfl⟩

private theorem checked {P : Ctx → Prop} {axs k} (hs : h_STATE c s) (h : P c → Fine c s axs k) :
    Fine c s axs (check P k) := by
  have same : check P k s = cond (P c) (k s) (.failure .invalid,s) := by rw [check, ← hs.1]
  by_cases p : P c
  · rw [Fine, same, pick p]; exact h p
  · exact .inl ⟨_,same.trans (skip p)⟩

private theorem infer {m : Op} (hs : h_STATE c s) (h : Safe c s m) : Fine c s [] (call m single) := by
  match e : m s with
  | (.success a,t) =>
    obtain ⟨rfl,ok⟩ := h _ _ e
    refine .inr ⟨[a],t,by rw [call, e]; rfl,hs.1 ▸ hs,hs.1 ▸ .refl,?_,hs.1 ▸ fun _ => id,rfl,hs.1 ▸ rfl⟩
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact hs.1 ▸ ok _ rfl
  | (.failure x,t) =>
    obtain ⟨rfl,_⟩ := h _ _ e
    exact .inl ⟨.raised x,by rw [call, e]⟩

private theorem grow {m : M H_hol_refs α H_hol_exn} {out P axs} (hs : h_STATE c s) (h : Grows c s m P)
    (k : ∀ d a, P d a → (∀ x ∈ out a, h_THM d x) ∧ assumptions d = axs ++ assumptions c) :
    Fine c s axs (call m out) := by
  rcases h with ⟨e,r⟩ | ⟨a,u,r,up,ok⟩
  · exact .inl ⟨.raised e,by rw [call, r]⟩
  have hs' := recordedState hs up
  have ok := k _ _ ok
  have keep : oracle (recorded u s) = oracle s := by obtain ⟨T,C,A,X,O⟩ := s; rfl
  refine .inr ⟨out a,recorded u s,by rw [call, r],?_⟩
  rw [← hs'.1]
  exact ⟨hs',.head ⟨u,rfl,up⟩ .refl,ok.1,liftThm (contextTheoryOk hs.2.1) up,keep,ok.2⟩

private theorem inSingle {d : Ctx} {a} (h : h_THM d a) : ∀ x ∈ single a, h_THM d x :=
  fun _ m => List.mem_singleton.mp m ▸ h

attribute [local irreducible] check fetch call in
/-- Every call is safe. Inference uses only the contracts proved in HOL4. -/
private theorem safe {l : List H_thm} (hs : h_STATE c s) (hl : ∀ t ∈ l, h_THM c t) :
    ∀ x : Call, Fine c s x.axioms (x.act l)
  | .refl t => checked hs fun ht => infer hs fun _ _ r => Facts.REFL_thm c t s _ _ ⟨ht,hs,r⟩
  | .assume t => checked hs fun ht => infer hs fun _ _ r => Facts.ASSUME_thm t s _ _ c ⟨r,ht,hs⟩
  | .beta t => checked hs fun ht => infer hs fun _ _ r => Facts.BETA_thm t s _ _ c ⟨r,ht,hs⟩
  | .sym _ => fetched hl fun a ha => infer hs fun _ _ r => Facts.SYM_thm a s _ _ c ⟨r,ha,hs⟩
  | .trans .. => fetched hl fun a ha => fetched hl fun b hb => infer hs fun _ _ r =>
      Facts.TRANS_thm c a b s _ _ ⟨ha,hb,hs,r⟩
  | .app .. => fetched hl fun a ha => fetched hl fun b hb => infer hs fun _ _ r =>
      Facts.MK_COMB_thm c a b s _ _ ⟨ha,hb,hs,r⟩
  | .eqMp .. => fetched hl fun a ha => fetched hl fun b hb => infer hs fun _ _ r =>
      Facts.EQ_MP_thm c a b s _ _ ⟨ha,hb,hs,r⟩
  | .deduct .. => fetched hl fun a ha => fetched hl fun b hb => infer hs fun _ _ r =>
      Facts.DEDUCT_ANTISYM_RULE_thm c a b s _ _ ⟨ha,hb,hs,r⟩
  | .discharge .. => fetched hl fun a ha => fetched hl fun b hb => infer hs fun _ _ r =>
      Facts.PROVE_HYP_thm _ c a b s _ _ ⟨ha,hb,hs,r⟩
  | .abs v _ => fetched hl fun a ha => checked hs fun hv => infer hs fun _ _ r =>
      Facts.ABS_thm v a s _ _ c ⟨r,hv,ha,hs⟩
  | .alpha _ h t => fetched hl fun a ha => checked hs fun k => infer hs fun _ _ r =>
      Facts.ALPHA_THM_thm c a h t s _ _ ⟨ha,k.1,k.2,hs,r⟩
  | .inst i _ => fetched hl fun a ha => checked hs fun hi => infer hs fun _ _ r =>
      Facts.INST_thm i a s _ _ c ⟨r,hi,ha,hs⟩
  | .instType i _ => fetched hl fun a ha => checked hs fun hi => infer hs fun _ _ r =>
      have h := Facts.INST_TYPE_thm c i a s _ _ ⟨hi,ha,hs,r⟩
      ⟨h.1,fun _ e => h.2.elim fun _ k => Exc.success.inj (k.1.symm.trans e) ▸ k.2⟩
  | .newType n k => grow hs (newTypeGrows hs n k) fun _ _ h => ⟨(fun _ m => nomatch m),h⟩
  | .newConstant n _ => checked hs fun ha => grow hs (newConstantGrows hs ha n) fun _ _ h =>
      ⟨(fun _ m => nomatch m),h⟩
  | .newAxiom _ => checked hs fun ht => grow hs (newAxiomGrows hs ht) fun _ _ h => ⟨inSingle h.1,h.2⟩
  | .specify _ => fetched hl fun _ ha => grow hs (specificationGrows ha hs) fun _ _ h => ⟨inSingle h.1,h.2⟩
  | .define _ => checked hs fun ht => grow hs (basicDefinitionGrows ht hs) fun _ _ h => ⟨inSingle h.1,h.2⟩
  | .defineType n f g _ => fetched hl fun _ ha => grow hs (typeDefinitionGrows ha hs n f g) fun _ _ h =>
      ⟨fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h.1.1) fun m => List.mem_singleton.mp m ▸ h.1.2,h.2⟩

end

theorem Continues.refl (S : Session) : Continues S S [] := ⟨⟨[],(List.append_nil _).symm⟩,.refl,rfl,rfl⟩

private theorem extendsTrans {a b c : Ctx} (h : h_extends a b) (k : h_extends b c) : h_extends a c :=
  match h with
  | .refl => k
  | .head x y => .head x (extendsTrans y k)

theorem Continues.trans {S T U : Session} {a b} (h : Continues S T a) (k : Continues T U b) :
    Continues S U (b ++ a) := by
  obtain ⟨⟨n,hn⟩,hc,ho,ha⟩ := h
  obtain ⟨⟨m,km⟩,kc,ko,ka⟩ := k
  exact ⟨⟨n ++ m,by rw [km, hn, List.append_assoc]⟩,extendsTrans kc hc,ko.trans ho,
    by rw [ka, ha, List.append_assoc]⟩

/-- One call preserves validity. A failing call changes nothing. -/
theorem step_valid {S T : Session} {x r} (h : Valid S) (e : step S x = (T,r)) :
    Valid T ∧ match r with
      | none => Continues S T x.axioms
      | some _ => T = S := by
  rcases safe h.state h.sound x with ⟨p,k⟩ | ⟨new,t,k,hs,ext,ok,keep,o,ax⟩ <;> rw [step, k] at e <;> cases e
  · exact ⟨h,rfl⟩
  · exact ⟨⟨hs,fun y m => (List.mem_append.mp m).elim (fun m => keep y (h.sound y m)) (ok y)⟩,
      ⟨new,rfl⟩,ext,o,ax⟩

/-- The calls that ran to completion. -/
def completed (l : List Call) : Option (Nat × Problem) → List Call
  | none => l
  | some (n,_) => l.take n

/-- The axioms added by a list of calls, newest first. -/
def axiomsOf (l : List Call) : List H_term := (l.map Call.axioms).reverse.flatten

/-- Every trace of calls leaves a valid session, whether or not it fails.
    Its theory extends the initial one by the axioms of completed calls. -/
theorem run_valid : ∀ (l : List Call) {S T : Session} {r}, Valid S → run S l = (T,r) →
    Valid T ∧ Continues S T (axiomsOf (completed l r))
  | [], S, T, r, h, e => by cases e; exact ⟨h,.refl S⟩
  | x::l, S, T, r, h, e => by
    rw [run] at e
    match k : step S x with
    | (U,some p) =>
      rw [k] at e; cases e
      have same : T = S := (step_valid h k).2
      exact ⟨same ▸ h,same ▸ .refl S⟩
    | (U,none) =>
      rw [k] at e
      obtain ⟨hu,first⟩ := step_valid h k
      have ih := run_valid l hu (T := (run U l).1) (r := (run U l).2) rfl
      have parts := Prod.mk.inj e
      refine ⟨parts.1 ▸ ih.1,?_⟩
      have calls : axiomsOf (completed (x::l) r) = axiomsOf (completed l (run U l).2) ++ x.axioms := by
        rw [← parts.2]
        cases (run U l).2 <;> simp [completed, axiomsOf]
      rw [calls, ← parts.1]
      exact first.trans ih.2

/-- Every theorem in the session is derivable in its final theory. -/
theorem run_sound {l S T r} (h : Valid S) (e : run S l = (T,r)) : ∀ t ∈ T.theorems, h_THM T.context t :=
  (run_valid l h e).1.sound

/-- A reference keeps its meaning for the rest of the session. -/
theorem run_keeps {l} {S T : Session} {r t} {p : Ref} (h : Valid S) (e : run S l = (T,r)) (k : S.theorems[p]? = some t) :
    T.theorems[p]? = some t := by
  obtain ⟨new,same⟩ := (run_valid l h e).2.theorems
  rw [same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp k).1, k]

/-- A reported failure names the first call that fails. The session is the
    one left by the calls before it. -/
theorem run_stops : ∀ (l : List Call) {S T : Session} {n p}, Valid S → run S l = (T,some (n,p)) →
    run S (l.take n) = (T,none) ∧ ∃ x, l[n]? = some x ∧ step T x = (T,some p)
  | [], _, _, _, _, _, e => nomatch congrArg Prod.snd e
  | x::l, S, T, n, p, h, e => by
    rw [run] at e
    match k : step S x with
    | (U,some q) =>
      rw [k] at e; cases e
      have same : T = S := (step_valid h k).2
      exact ⟨congrArg (·,(none : Option (Nat × Problem))) same.symm,x,rfl,by rw [same] at k ⊢; exact k⟩
    | (U,none) =>
      rw [k] at e
      have parts := Prod.mk.inj e
      match m : (run U l).2 with
      | none => rw [m] at parts; exact nomatch parts.2
      | some (j,q) =>
        rw [m] at parts
        cases parts.2
        have ih := run_stops l (step_valid h k).1 (Prod.ext parts.1 m : run U l = (T,some (j,p)))
        refine ⟨?_,ih.2⟩
        rw [List.take_succ_cons, run, k]
        simp only [ih.1]
        rfl

/- Evaluate a trace call by call. -/

theorem check_pass {P : Ctx → Prop} {k : Act} {s} (h : P (h_the_context s)) : check P k s = k s := pick h
theorem check_stop {P : Ctx → Prop} {k : Act} {s} (h : ¬P (h_the_context s)) :
    check P k s = (.failure .invalid,s) := skip h
theorem fetch_found {l : List H_thm} {p : Ref} {t k} (h : l[p]? = some t) : fetch l p k = k t := by
  rw [fetch, h]
theorem fetch_missing {l : List H_thm} {p : Ref} {k s} (h : l[p]? = none) :
    fetch l p k s = (.failure (.unknown p),s) := by rw [fetch, h]
theorem call_returns {m : M H_hol_refs α H_hol_exn} {s a t} {out : α → List H_thm}
    (h : m s = (.success a,t)) : call m out s = (.success (out a),t) := by rw [call, h]
theorem call_raises {m : M H_hol_refs α H_hol_exn} {s e t} {out : α → List H_thm}
    (h : m s = (.failure e,t)) : call m out s = (.failure (.raised e),t) := by rw [call, h]

theorem run_next {S : Session} {x l new t T r} (h : x.act S.theorems S.state = (.success new,t))
    (rest : run ⟨S.theorems ++ new,t⟩ l = (T,r)) :
    run S (x::l) = (T,r.map fun (n,e) => (n + 1,e)) := by
  rw [run, step, h]; simp only [rest]
theorem run_fails {S : Session} {x l e t} (h : x.act S.theorems S.state = (.failure e,t)) :
    run S (x::l) = (⟨S.theorems,t⟩,some (0,e)) := by rw [run, step, h]

/- The initial session has no theorems. Its oracle is arbitrary. -/

noncomputable def initial (o : Nat → Prop) : Session :=
  ⟨[],.hol_refs (tys Synth.h_init_ctxt) (tms Synth.h_init_ctxt) [] Synth.h_init_ctxt o⟩

theorem initial_valid (o) : Valid (initial o) := ⟨⟨rfl,.refl,rfl,rfl,rfl⟩,fun _ m => nomatch m⟩

end Hol2Lean.Candle.Monadic.Session
