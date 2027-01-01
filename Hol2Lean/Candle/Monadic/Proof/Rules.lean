import Hol2Lean.Candle.Monadic.Proof.BasicRules

/- The inference rules that match equations or compare propositions. Each
   proof follows the kernel's case split and ends in one generated rule. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard
open Synth (H_term H_type h_typeof h_term_CASE h_type_CASE h_equation h_proves h_has_type h_ACONV)

theorem freeInAll (v t : H_term) : h_vfree_in v t = Synth.h_VFREE_IN v t := by
  induction t <;> simp_all [h_vfree_in, Synth.h_VFREE_IN, termEq, eq_comm]

/-- A derivable application of a constant named "=" is an equation. -/
theorem headType {c l a x y}
    (p : h_THM c (.Sequent l (.Comb (.Comb (.Const (lit "=") a) x) y))) : a = eqTy (h_typeof x) :=
  let wf := sequentTyped (j := (theoryOf c,l)) (t := .Comb (.Comb (.Const (lit "=") a) x) y) p
  eqHead (c := c) (a := a) (x := x) wf.1.2.2 wf.2.1.ok.1

theorem equationParts {c l x y} (p : h_proves (theoryOf c,l) (h_equation x y)) :
    h_TERM c x ∧ h_TERM c y ∧ h_typeof x = h_typeof y :=
  let wf := (sequentTyped p).2.1
  ⟨wf.ok.1.2.1,wf.ok.2.1,sameType wf⟩

theorem aconvSymm {x y} (h : h_ACONV x y) : h_ACONV y x :=
  (cmpEq y x).mp (cmpSymm ((cmpEq x y).mpr h))

theorem eqMpCorrect {c t u} (p : h_THM c t) (q : h_THM c u) : Correct c (h_EQ_MP t u) := by
  have fail : Correct c (h_raise_Failure (lit "EQ_MP")) := failedWith _
  cases t with
  | Sequent l t =>
    cases u with
    | Sequent r d =>
      cases t <;> try exact fail
      case Comb f y =>
        cases f <;> try exact fail
        case Comb h x =>
          cases h <;> try exact fail
          case Const n a =>
            rw [Monadic.Facts.EQ_MP_def]
            simp only [h_term_CASE, nameCase, letIn, matchName]
            apply guardOk
            intro name
            change n = lit "=" at name
            subst n
            refine guardOk fun mid => returned ?_
            have e := headType p
            subst a
            have hx := (equationParts (c := c) (l := l) (x := x) (y := y) p).1
            have conv := (aconvEq hx (theoremTerms c r d q).2).mp mid
            rw [unionEq]
            exact Synth.Syntax.proves_EQ_MP l r x d y (theoryOf c) ⟨p,q,conv⟩

theorem deductCorrect {c t u s} (p : h_THM c t) (q : h_THM c u) (hs : h_STATE c s) :
    Safe c s (h_DEDUCT_ANTISYM_RULE t u) := by
  cases t with
  | Sequent l x =>
    cases u with
    | Sequent r y =>
      rw [Monadic.Facts.DEDUCT_ANTISYM_RULE_def]
      refine Safe.step (safeRun (theoremTerms c l x p).2 hs y) (returned ?_ s)
      rw [unionEq, removeEq, removeEq]
      exact Synth.Syntax.proves_DEDUCT_ANTISYM x y l r (theoryOf c) ⟨p,q⟩

theorem absParts {c v b} (h : h_TERM c (.Abs v b)) :
    ∃ n a, v = H_term.Var n a ∧ h_TYPE c a ∧ h_TERM c b :=
  (Synth.Syntax.term_ok_def.2.2.2 (sigOf c) v b).mp h

theorem betaCorrect {c t s} (ht : h_TERM c t) (hs : h_STATE c s) : Safe c s (h_BETA t) := by
  have fail : Safe c s (h_raise_Failure (lit "BETA: not a trivial beta-redex")) := failedWith _ s
  cases t <;> try exact fail
  case Comb f x =>
    cases f <;> try exact fail
    case Abs v b =>
      rw [Monadic.Facts.BETA_def]
      refine Safe.choose (fun same => ?_) fun _ => fail
      have same := (termEq x v).mp same
      subst x
      obtain ⟨n,a,rfl,ty,ok⟩ := absParts ht.1
      refine Safe.step (safeRun ht hs b) (returned ?_ s)
      exact Synth.Syntax.proves_BETA b (theoryOf c) a n ⟨contextTheoryOk hs.2.1,ty,ok⟩

theorem absCorrect {c v t s} (hv : h_TERM c v) (p : h_THM c t) (hs : h_STATE c s) :
    Safe c s (h_ABS v t) := by
  have fail : Safe c s (h_raise_Failure (lit "ABS: not an equation")) := failedWith _ s
  cases t with
  | Sequent l t =>
    cases v <;> try exact fail
    case Var n a =>
      cases t <;> try exact fail
      case Comb f y =>
        cases f <;> try exact fail
        case Comb h x =>
          cases h <;> try exact fail
          case Const k d =>
            rw [Monadic.Facts.ABS_def]
            simp only [pairCase, h_term_CASE, nameCase, letIn, matchName]
            refine Safe.choose (fun name => ?_) fun _ => fail
            change k = lit "=" at name
            subst k
            refine Safe.choose (fun _ => failedWith _ s) fun free => ?_
            have e := headType p
            subst d
            have hx := (equationParts (c := c) (l := l) (x := x) (y := y) p).1
            have ok : h_TERM c (.Abs (.Var n a) x) :=
              (Synth.Syntax.term_ok_def.2.2.2 (sigOf c) _ x).mpr ⟨n,a,rfl,hv,hx⟩
            refine Safe.step (safeRun ok hs _) (returned ?_ s)
            exact Synth.Syntax.proves_ABS l x y (theoryOf c) a n
              ⟨fun h => free (h.elim fun z k => ⟨z,k.1,(freeInAll _ z).mpr k.2⟩),hv,p⟩

/-- HOL4 compiles the pattern `Tyapp "fun" [a; b]` to byte and list tests. -/
theorem funCases {α : Type _} (no : α) (yes : H_type → H_type → α) (t : H_type) :
    let r := h_type_CASE t (fun _ => no) fun n args =>
      listCase n.bytes no fun b r => cond (b = 102) (listCase r no fun b r =>
        cond (b = 117) (listCase r no fun b r => cond (b = 110)
          (listCase r (listCase args no fun a r => listCase r no fun b r =>
            listCase r (yes a b) fun _ _ => no) fun _ _ => no) no) no) no
    (∃ a b, t = h_mk_fun_ty a b ∧ r = yes a b) ∨ ((∀ a b, t ≠ h_mk_fun_ty a b) ∧ r = no) := by
  intro r
  by_cases arrow : ∃ a b, t = h_mk_fun_ty a b
  · obtain ⟨a,b,rfl⟩ := arrow
    refine .inl ⟨a,b,rfl,?_⟩
    change cond ((102 : UInt8) = 102) (cond ((117 : UInt8) = 117)
      (cond ((110 : UInt8) = 110) (yes a b) no) no) no = _
    simp [cond]
  · refine .inr ⟨fun a b e => arrow ⟨a,b,e⟩,?_⟩
    rcases t with _ | ⟨⟨_ | ⟨b,r'⟩⟩,args⟩ <;> try rfl
    have split {p : Prop} {x : α} (h : p → x = no) : cond p x no = no := by
      by_cases k : p <;> simp [cond, k, h]
    refine split fun h => ?_
    subst b
    rcases r' with _ | ⟨b,r'⟩ <;> try rfl
    refine split fun h => ?_
    subst b
    rcases r' with _ | ⟨b,r'⟩ <;> try rfl
    refine split fun h => ?_
    subst b
    rcases r' with _ | _ <;> rcases args with _ | ⟨a,_ | ⟨b,_ | _⟩⟩ <;> try rfl
    exact absurd ⟨a,b,rfl⟩ arrow

private theorem matchFun {c s} {no : Op} (yes : H_type → Op) (fail : Safe c s no) (t)
    (ok : ∀ a b, t = h_mk_fun_ty a b → Safe c s (yes a)) :
    Safe c s (h_type_CASE t (fun _ => no) fun n args =>
      listCase n.bytes no fun b r => cond (b = 102) (listCase r no fun b r =>
        cond (b = 117) (listCase r no fun b r => cond (b = 110)
          (listCase r (listCase args no fun a r => listCase r no fun _ r =>
            listCase r (yes a) fun _ _ => no) fun _ _ => no) no) no) no) := by
  rcases funCases no (fun a _ => yes a) t with ⟨a,b,e,k⟩ | ⟨_,k⟩
  · exact Eq.mpr (congrArg (Safe c s) k) (ok a b e)
  · exact Eq.mpr (congrArg (Safe c s) k) fail

theorem combTerm {c f x b} (std : Synth.h_is_std_sig (sigOf c)) (hf : h_TERM c f)
    (hx : h_TERM c x) (e : h_typeof f = h_mk_fun_ty (h_typeof x) b) : h_TERM c (.Comb f x) :=
  ⟨hf,hx,b,Synth.Syntax.has_type_rules.2.2.1 (h_typeof x) b f x
    ⟨Eq.mp (congrArg (h_has_type f) e) (typing std f hf).1,(typing std x hx).1⟩⟩

theorem combCorrect {c t u s} (p : h_THM c t) (q : h_THM c u) (hs : h_STATE c s) :
    Safe c s (h_MK_COMB (t,u)) := by
  have fail : Safe c s (h_raise_Failure (lit "MK_COMB: not both equations")) := failedWith _ s
  have types : Safe c s (h_raise_Failure (lit "MK_COMB: types do not agree")) := failedWith _ s
  cases t with
  | Sequent l t =>
    cases u with
    | Sequent r u =>
      cases t <;> try exact fail
      case Comb z g =>
        cases z <;> try exact fail
        case Comb z f =>
          cases z <;> try exact fail
          case Const n a =>
            rw [Monadic.Facts.MK_COMB_def]
            simp only [pairCase, h_term_CASE, nameCase, letIn, matchName]
            refine Safe.choose (fun name => ?_) fun _ => fail
            change n = lit "=" at name
            subst n
            cases u <;> try exact fail
            case Comb z y =>
              cases z <;> try exact fail
              case Comb z x =>
                cases z <;> try exact fail
                case Const k b =>
                  refine Safe.choose (fun name => ?_) fun _ => fail
                  change k = lit "=" at name
                  subst k
                  have ea := headType p
                  have eb := headType q
                  subst a b
                  have f := equationParts (c := c) (l := l) (x := f) (y := g) p
                  have v := equationParts (c := c) (l := r) (x := x) (y := y) q
                  refine Safe.step (typeRun f.2.1 hs) ?_
                  refine matchFun _ types _ fun a b arrow => ?_
                  refine Safe.step (typeRun v.2.1 hs) ?_
                  refine Safe.choose (fun same => ?_) fun _ => types
                  have same := (typeEq _ _).mp same
                  have ok := combTerm (standardSig hs.2.1) f.1 v.1 (f.2.2.trans (arrow.trans
                    (congrArg (fun t => h_mk_fun_ty t b) (same.symm.trans v.2.2.symm))))
                  refine Safe.step (safeRun ok hs _) (returned ?_ s)
                  rw [unionEq]
                  exact Synth.Syntax.proves_MK_COMB l r _ x g y (theoryOf c) ⟨p,q,ok.2.2⟩

/- ALPHA_THM replaces a theorem's hypotheses and conclusion. -/

theorem hypMember : ∀ l a x, x ∈ h_list_to_hypset l a → x ∈ l ∨ x ∈ a
  | [], a, x, h => by rw [h_list_to_hypset] at h; exact .inr h
  | y::l, a, x, h => by
    rw [h_list_to_hypset, unionEq] at h
    exact (hypMember l _ x h).elim (fun k => .inl (.tail _ k)) fun k =>
      unionEvery (P := fun z => z ∈ y::l ∨ z ∈ a) [y] a
        (fun z m => .inl (List.mem_singleton.mp m ▸ List.mem_cons_self)) (fun _ m => .inr m) x k

theorem hypOrdered : ∀ l {a}, Ordered a → Ordered (h_list_to_hypset l a)
  | [], _, h => by rw [h_list_to_hypset]; exact h
  | y::l, a, h => by
    rw [h_list_to_hypset, unionEq]
    exact hypOrdered l (merged [y] a (List.pairwise_singleton _ _) h).ordered

theorem mapTypes {c s} (hs : h_STATE c s) : ∀ l, every (h_TERM c) l →
    h_map h_type_of l s = ((.success (l.map h_typeof),s) : Exc _ H_hol_exn × _)
  | [], _ => by rw [h_map]; rfl
  | x::l, h => by
    rw [h_map]
    change stExBind (h_type_of x) (fun a => stExBind (h_map h_type_of l) fun r =>
      stExReturn (a::r)) s = _
    rw [bindSuccess (op := h_type_of x) (typeRun (h x List.mem_cons_self) hs),
      bindSuccess (op := h_map h_type_of l) (mapTypes hs l fun y m => h y (.tail _ m))]
    rfl

theorem alphaCorrect {c t l q s} (p : h_THM c t) (hl : every (h_TERM c) l) (hq : h_TERM c q)
    (hs : h_STATE c s) : Safe c s (h_ALPHA_THM t (l,q)) := by
  have fail : Safe c s (h_raise_Failure (lit "ALPHA_THM")) := failedWith _ s
  cases t with
  | Sequent k d =>
    rw [Monadic.Facts.ALPHA_THM_def]
    refine Safe.choose (fun same => ?_) fun _ => fail
    refine Safe.choose (fun cover => ?_) fun _ => fail
    have ok : every (h_TERM c) (h_list_to_hypset l []) :=
      fun x h => (hypMember l [] x h).elim (hl x) nofun
    refine Safe.step (mapTypes hs _ ok) ?_
    refine Safe.choose (fun bools => ?_) fun _ => fail
    refine returned ?_ s
    have terms := theoremTerms c k d p
    have std := standardSig hs.2.1
    have valid : every (Valid (sigOf c)) (h_list_to_hypset l []) := fun x h =>
      validOf (ok x h) (Eq.mp (congrArg (h_has_type x)
        ((typeEq _ _).mp (bools _ (List.mem_map.mpr ⟨x,h,rfl⟩)))) (typing std x (ok x h)).1)
    have wide := weaken (thy := theoryOf c) (l := k) (p := d) p (hypOrdered l .nil) valid
      fun x h => (cover x h).elim fun y m =>
        ⟨y,m.1,(cmpEq x y).mpr ((aconvEq (terms.1 x h) (ok y m.1)).mp m.2)⟩
    have self := Synth.Syntax.proves_REFL q (theoryOf c) ⟨contextTheoryOk hs.2.1,hq⟩
    have mp := Synth.Syntax.proves_EQ_MP [] _ q d q (theoryOf c)
      ⟨self,wide,aconvSymm ((aconvEq terms.2 hq).mp same)⟩
    rwa [leftNil] at mp

end Hol2Lean.Candle.Monadic.Proof
