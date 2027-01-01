import Hol2Lean.Candle.Monadic.Proof.Subst

/- Type instantiation. The kernel signals a capture with the Clash exception
   and handles it at the binder. It computes INST_CORE, where a clash is an
   ordinary result. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type h_typeof h_VSUBST h_VFREE_IN h_has_type h_term_CASE h_TERM_IMAGE
  h_TYPE_SUBST h_INST_CORE)

abbrev TySubst := List (H_type × H_type)
abbrev Types (c : Ctx) (i : TySubst) := every (uncurry fun x y => h_TYPE c x ∧ h_TYPE c y) i

theorem revType {α : Type _} [Nonempty α] (x : H_type) : ∀ (i : List (α × H_type)) d,
    h_rev_assocd_type x i d = revAssocd x i d
  | [], d => by rw [Monadic.Facts.rev_assocd_type_def α]; rfl
  | (_,_)::i, d => by
    rw [Monadic.Facts.rev_assocd_type_def α]
    simp only [listCase, pairCase, typeEq, revType x i d]
    rfl

theorem typeSubstEq (i) : ∀ a, h_type_subst i a = h_TYPE_SUBST i a :=
  Synth.type_induct (fun n => by
      rw [Monadic.Facts.type_subst_def.1, Synth.Syntax.TYPE_SUBST_def.1]
      exact revType (H_type.Tyvar n) i (H_type.Tyvar n))
    fun n l ih => by
      have args : ∀ l : List H_type, (∀ a ∈ l, h_type_subst i a = h_TYPE_SUBST i a) →
          h_qmap_type_subst i l = l.map (h_TYPE_SUBST i) := by
        intro l
        induction l with
        | nil => intro _; rw [Monadic.Facts.type_subst_def.2]; rfl
        | cons x l jh =>
          intro h
          rw [Monadic.Facts.type_subst_def.2]
          simp only [listCase, letIn, h x List.mem_cons_self, jh fun a m => h a (.tail _ m)]
          exact shortcut fun e => by rw [e.1, e.2]
      rw [Monadic.Facts.type_subst_def.1]
      simp only [Synth.h_type_CASE, letIn, args l ih]
      rw [Synth.Syntax.TYPE_SUBST_def.2]
      exact shortcut fun e => by rw [e]

theorem substType {c i} (h : Types c i) : ∀ a, h_TYPE c a → h_TYPE c (h_TYPE_SUBST i a) :=
  Synth.type_induct (fun n ok => by
      rw [Synth.Syntax.TYPE_SUBST_def.1]
      rcases revMem (H_type.Tyvar n) (.Tyvar n) i with m | e
      · exact (h _ m).1
      · rw [e]; exact ok)
    fun n l ih ok => by
      rw [Synth.Syntax.TYPE_SUBST_def.2]
      have k := appOK.mp ok
      exact appOK.mpr ⟨by rw [List.length_map]; exact k.1,fun _ m =>
        (List.mem_map.mp m).elim fun a e => e.2 ▸ ih a e.1 (k.2 a e.1)⟩

theorem typesGood {c i} (h : Types c i) : GoodTypes (readSig (sigOf c)).1 (pairs readType i) :=
  goodTypes (s := sigOf c) fun _ m => (List.mem_map.mp m).elim fun p k => k.2 ▸ (h p k.1).1

theorem instTerm {c i t} (std : Synth.h_is_std_sig (sigOf c)) (h : Types c i) (ht : h_TERM c t) :
    h_TERM c (Synth.h_INST i t) :=
  (readOk _ _).mpr (Eq.mpr (congrArg (TermOk (readSig (sigOf c))) (readInst std ht i))
    (instTyped (typesGood h) ⟨(readOk _ _).mp ht,readHas (typing std t ht).1⟩).1)

def agree : Result H_term → Exc H_term H_hol_exn
  | .result t => .success t
  | .clash t => .failure (.Clash t)

theorem pick {p : Prop} {a b : α} (h : p) : cond p a b = a := ite_eq_left h
theorem skip {p : Prop} {a b : α} (h : ¬p) : cond p a b = b := ite_eq_right h

private theorem onClash {u : α} {a b : β} : cond (isClash (Result.clash u)) a b = a := pick trivial
private theorem onResult {u : α} {a b : β} : cond (isClash (Result.result u)) a b = b := skip id
private theorem done {u : α} {a b : β} : cond (isResult (Result.result u)) a b = a := pick trivial
private theorem notDone {u : α} {a b : β} : cond (isResult (Result.clash u)) a b = b := skip id

theorem bindFailure {m : M σ α ε} {s t : σ} {x : ε} (run : m s = (.failure x,t)) (f : α → M σ β ε) :
    stExBind m f s = (.failure x,t) := by rw [stExBind, run]

theorem handleSuccess {m : M H_hol_refs α H_hol_exn} {s t a} (run : m s = (.success a,t)) (g) :
    h_handle_Clash m g s = (.success a,t) := by
  simp only [h_handle_Clash, run]
  rfl

theorem handleClash {m : M H_hol_refs α H_hol_exn} {s t u} (run : m s = (.failure (.Clash u),t)) (g) :
    h_handle_Clash m g s = g u t := by
  simp only [h_handle_Clash, run]
  rfl

theorem rootVar (i n a s) :
    h_inst_aux [] i (.Var n a) s = (.success (.Var n (h_type_subst i a)),s) := by
  rw [Monadic.Facts.inst_aux_def]
  simp only [h_term_CASE, letIn, termEq, revTerm]
  rw [cond, ite_eq_left (show revAssocd _ [] (H_term.Var n a) = .Var n a from rfl)]
  rw [shortcut (fun e => by rw [e])]
  rfl

theorem destVar (n a s) : h_dest_var (.Var n a) s = (.success (n,a),s) := by rw [h_dest_var]; rfl

private theorem renamed {c b n a} (std : Synth.h_is_std_sig (sigOf c)) (ty : h_TYPE c a)
    (ok : h_TERM c b) (x) : h_TERM c (h_vsubst_aux [(.Var x a,.Var n a)] b) := by
  rw [substAux b (boundTerm ok)]
  refine substTerm std (fun u y m => ?_) ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  exact ⟨n,a,rfl,Synth.Syntax.has_type_rules.1 _ _,ty⟩


/-- The two definitions at a binder, with the destructors of variables run. -/
private theorem auxAbs (e : Env) (i : TySubst) (v b : H_term) :
    h_inst_aux e i (.Abs v b) = stExBind (h_inst_aux [] i v) fun v' =>
      h_handle_Clash (stExBind (h_inst_aux ((v,v')::e) i b) fun b' =>
          cond (v = v' ∧ b = b') (stExReturn (.Abs v b)) (stExReturn (.Abs v' b'))) fun u =>
        cond (¬u = v') (h_raise_Clash u) (stExBind (h_inst_aux [] i b) fun r =>
          stExBind (h_dest_var (h_variant (h_frees r) v')) (uncurry fun x d =>
            stExBind (h_dest_var v) (uncurry fun _ a =>
              stExBind (h_inst_aux ((.Var x a,.Var x d)::e) i (h_vsubst_aux [(.Var x a,v)] b)) fun w =>
                stExReturn (.Abs (h_variant (h_frees r) v') w)))) := by
  rw [Monadic.Facts.inst_aux_def]
  simp only [h_term_CASE, termEq]
  rfl

theorem coreAbs (e : Env) (i : TySubst) (n a) (b : H_term) :
    let d := h_TYPE_SUBST i a
    let r := h_INST_CORE ((.Var n a,.Var n d)::e) i b
    let x := Synth.h_VARIANT (h_INST_CORE [] i b).value n.bytes d
    let r' := h_INST_CORE ((.Var x a,.Var x d)::e) i (h_VSUBST [(.Var x a,.Var n a)] b)
    h_INST_CORE e i (.Abs (.Var n a) b) =
      cond (isResult r) (.result (.Abs (.Var n d) r.value))
        (cond (¬clashed r = .Var n d) r
          (cond (isResult r') (.result (.Abs (.Var x d) r'.value)) r')) :=
  Synth.Syntax.INST_CORE_def.2.2.2 _ _ _ _

theorem instAux {c i} (std : Synth.h_is_std_sig (sigOf c)) (good : Types c i) :
    ∀ t, h_TERM c t → ∀ e s, h_inst_aux e i t s = (agree (h_INST_CORE e i t),s)
  | .Var n a, _, e, s => by
    rw [Monadic.Facts.inst_aux_def, Synth.Syntax.INST_CORE_def.1]
    simp only [h_term_CASE, letIn, termEq, revTerm, typeSubstEq]
    rw [shortcut (fun e => by rw [e] : h_TYPE_SUBST i a = a → H_term.Var n a = .Var n (h_TYPE_SUBST i a))]
    by_cases h : revAssocd (H_term.Var n (h_TYPE_SUBST i a)) e (.Var n a) = .Var n a
    · rw [cond, ite_eq_left h, cond, ite_eq_left h]; rfl
    · rw [cond, ite_eq_right h, cond, ite_eq_right h]; rfl
  | .Const n a, _, e, s => by
    rw [Monadic.Facts.inst_aux_def, Synth.Syntax.INST_CORE_def.2.1]
    simp only [h_term_CASE, letIn, typeSubstEq]
    rw [shortcut (fun e => by rw [e])]
    rfl
  | .Comb f x, h, e, s => by
    have hf := instAux std good f h.1 e s
    have hx := instAux std good x h.2.1 e s
    rw [Monadic.Facts.inst_aux_def, Synth.Syntax.INST_CORE_def.2.2.1]
    simp only [h_term_CASE, letIn]
    cases kf : h_INST_CORE e i f with
    | clash u =>
      rw [kf] at hf
      rw [bindFailure (m := h_inst_aux e i f) hf, onClash]; rfl
    | result u =>
      rw [kf] at hf
      rw [bindSuccess (op := h_inst_aux e i f) hf, onResult]
      cases kx : h_INST_CORE e i x with
      | clash w =>
        rw [kx] at hx
        rw [bindFailure (m := h_inst_aux e i x) hx, onClash]; rfl
      | result w =>
        rw [kx] at hx
        rw [bindSuccess (op := h_inst_aux e i x) hx, onResult,
          shortcut (fun e => by rw [e.1, e.2])]
        rfl
  | .Abs v b, h, e, s => by
    obtain ⟨n,a,rfl,ty,ok⟩ := absParts h
    have hb := instAux std good b ok ((.Var n a,.Var n (h_TYPE_SUBST i a))::e) s
    have root := (instAux std good b ok [] s).trans (by rw [rootResult std ok (typesGood good)]; rfl :
      _ = (Exc.success (Synth.h_INST i b),s))
    have first : h_inst_aux [] i (.Var n a) s = (.success (.Var n (h_TYPE_SUBST i a)),s) := by
      rw [rootVar, typeSubstEq]
    rw [auxAbs, coreAbs, bindSuccess (op := h_inst_aux [] i (.Var n a)) first]
    cases kb : h_INST_CORE ((.Var n a,.Var n (h_TYPE_SUBST i a))::e) i b with
    | result u =>
      rw [kb] at hb
      rw [handleSuccess (a := H_term.Abs (.Var n (h_TYPE_SUBST i a)) u) (t := s), done]
      · rfl
      · rw [bindSuccess (op := h_inst_aux _ i b) hb, shortcut (fun e => by rw [← e.1, ← e.2])]
        rfl
    | clash u =>
      rw [kb] at hb
      rw [handleClash (bindFailure (m := h_inst_aux _ i b) hb _), notDone]
      by_cases same : u = .Var n (h_TYPE_SUBST i a)
      · have no : ¬¬u = .Var n (h_TYPE_SUBST i a) := fun h => h same
        have retry (x) := instAux std good (h_vsubst_aux [(.Var x a,.Var n a)] b)
          (renamed std ty ok x)
          ((.Var x a,.Var x (h_TYPE_SUBST i a))::e) s
        rw [skip no, skip (p := ¬clashed (.clash u) = _) no,
          bindSuccess (op := h_inst_aux [] i b) root, variantFrees,
          bindSuccess (op := h_dest_var _) (destVar _ _ s), uncurry,
          bindSuccess (op := h_dest_var _) (destVar n a s), uncurry, substAux b (boundTerm ok)]
        rw [show (h_INST_CORE [] i b).value = Synth.h_INST i b from rfl]
        generalize Synth.h_VARIANT (Synth.h_INST i b) n.bytes (h_TYPE_SUBST i a) = x
        have retry := retry x
        rw [substAux b (boundTerm ok)] at retry
        cases kr : h_INST_CORE ((.Var x a,.Var x (h_TYPE_SUBST i a))::e) i
          (h_VSUBST [(.Var x a,.Var n a)] b) with
        | result w =>
          rw [kr] at retry
          rw [bindSuccess (op := h_inst_aux _ i _) retry, done]
          rfl
        | clash w =>
          rw [kr] at retry
          rw [bindFailure (m := h_inst_aux _ i _) retry, notDone]
          rfl
      · rw [pick same, pick (p := ¬clashed (.clash u) = _) same]
        rfl
termination_by t => h_my_term_size t
decreasing_by all_goals simp only [h_my_term_size, retrySize, Synth.add_eq, id, bit1] <;> omega

theorem nilType : ∀ a, h_TYPE_SUBST [] a = a :=
  Synth.type_induct (fun n => by rw [Synth.Syntax.TYPE_SUBST_def.1]; rfl) fun n l ih => by
    rw [Synth.Syntax.TYPE_SUBST_def.2, (List.map_congr_left (g := id) ih).trans (List.map_id l)]

private theorem nilCore : ∀ t, Bound t → ∀ e, Diagonal e → h_INST_CORE e [] t = .result t
  | .Var n a, _, e, h => by
    have self : ∀ e, Diagonal e → revAssocd (H_term.Var n a) e (.Var n a) = .Var n a := by
      intro e h
      rcases revMem (H_term.Var n a) (.Var n a) e with m | k
      · exact (termEq _ _).mp (h _ m)
      · exact k
    rw [Synth.Syntax.INST_CORE_def.1]
    simp only [letIn, nilType]
    exact pick (self e h)
  | .Const n a, _, e, _ => by rw [Synth.Syntax.INST_CORE_def.2.1, nilType]
  | .Comb f x, h, e, k => by
    rw [Synth.Syntax.INST_CORE_def.2.2.1, nilCore f h.1 e k, nilCore x h.2 e k]
    simp only [letIn]
    rw [onResult, onResult]
    rfl
  | .Abs _ b, ⟨⟨n,a,rfl⟩,h⟩, e, k => by
    rw [coreAbs]
    simp only [nilType, nilCore b h _ (k.push (.Var n a))]
    exact pick trivial

theorem instRun {c i t s} (good : Types c i) (ht : h_TERM c t) (hs : h_STATE c s) :
    h_inst i t s = (.success (Synth.h_INST i t),s) := by
  have std := standardSig hs.2.1
  rw [Monadic.Facts.inst_def]
  by_cases e : i = []
  · subst e
    rw [pick rfl]
    change _ = (Exc.success (h_INST_CORE [] [] t).value,s)
    rw [nilCore t (boundTerm ht) [] emptyDiag]
    rfl
  · rw [skip e, instAux std good t ht [] s, rootResult std ht (typesGood good)]
    rfl

theorem imageRuns {s} {f : H_term → M H_hol_refs H_term H_hol_exn} {g : H_term → H_term} :
    ∀ l, Ordered l → (∀ t ∈ l, f t s = (.success (g t),s)) →
      h_term_image f l s = (.success (h_TERM_IMAGE g l),s)
  | [], _, _ => by rw [h_term_image, h_TERM_IMAGE]; rfl
  | x::l, ord, h => by
    have rest := imageRuns l (List.pairwise_cons.mp ord).2 fun t m => h t (.tail _ m)
    rw [h_term_image, ← imageStep ord]
    change stExBind (f x) (fun _ => stExBind (h_term_image f l) fun _ => stExReturn _) s = _
    rw [bindSuccess (h x List.mem_cons_self), bindSuccess (op := h_term_image f l) rest]
    rfl

/-- Type instantiation of a theorem always succeeds. -/
theorem instTypeRun {c i l d s} (good : Types c i) (p : h_THM c (.Sequent l d)) (hs : h_STATE c s) :
    h_INST_TYPE i (.Sequent l d) s =
      (.success (.Sequent (h_TERM_IMAGE (Synth.h_INST i) l) (Synth.h_INST i d)),s) := by
  have ht := theoremTerms c l d p
  rw [Monadic.Facts.INST_TYPE_def]
  simp only [letIn]
  rw [bindSuccess (op := h_term_image _ l)
      (imageRuns l (orderedProof p) fun t m => instRun good (ht.1 t m) hs),
    bindSuccess (op := h_inst i d) (instRun good ht.2 hs)]
  rfl

theorem instTypeCorrect {c i t s r s'} (good : Types c i) (p : h_THM c t) (hs : h_STATE c s)
    (run : h_INST_TYPE i t s = (r,s')) : s' = s ∧ ∃ u, r = .success u ∧ h_THM c u := by
  cases t with
  | Sequent l d =>
    have e := (instTypeRun good p hs).symm.trans run
    exact ⟨(congrArg Prod.snd e).symm,_,(congrArg Prod.fst e).symm,
      Synth.Syntax.proves_INST_TYPE d l (theoryOf c) i
        ⟨fun _ m => (List.mem_map.mp m).elim fun q k => k.2 ▸ (good q k.1).1,p⟩⟩

end Hol2Lean.Candle.Monadic.Proof
