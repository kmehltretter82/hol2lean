import Hol2Lean.CakeML.Evaluation

namespace Hol2Lean.CakeML.Ref

def Agree (k : Nat) (f g : Runner α A) : Prop :=
  ∀ s env, s.clock ≤ k → f s env = g s env ∧ (f s env).1.clock ≤ s.clock

theorem seqAgree {f g : Recur α} {k : Nat} {es : List Expr}
    (h : ∀ e ∈ es, Agree k (f e) (g e)) :
    Agree k (sequence (es.map f)) (sequence (es.map g)) := by
  induction es
  case nil => exact fun _ _ _ => ⟨rfl,Nat.le_refl _⟩
  case cons e es ih =>
    intro s env le
    obtain ⟨same,less⟩ := h e (.head _) s env le
    simp only [List.map_cons,sequence,← same]
    rcases hv : f e s env with ⟨mid,v|err⟩ <;> simp only [hv] at less ⊢
    case err => exact ⟨trivial,less⟩
    obtain ⟨eq,lt⟩ := ih (fun x hx => h _ (.tail _ hx)) mid env (Nat.le_trans less le)
    rw [← eq]
    rcases hr : sequence (es.map f) mid env with ⟨_,_|_⟩ <;> rw [hr] at lt <;> exact ⟨rfl,Nat.le_trans lt less⟩

theorem thenAgree {a b : State α × Result A Val} {p q : State α → A → State α × Result B Val}
    {n : Nat} (h : a = b ∧ a.1.clock ≤ n)
    (rest : ∀ s v, s.clock ≤ n → p s v = q s v ∧ (p s v).1.clock ≤ s.clock) :
    andThen a p = andThen b q ∧ (andThen a p).1.clock ≤ n := by
  obtain ⟨rfl,le⟩ := h
  rcases a with ⟨s,v|err⟩
  · exact (rest s v le).imp_right (Nat.le_trans · le)
  · exact ⟨rfl,le⟩

theorem dispatchAgree {f g : Recur α} {k : Nat}
    (call : ∀ e s env, s.clock < k → f e s env = g e s env ∧ (f e s env).1.clock ≤ s.clock)
    (op vs) (s : State α) (le : s.clock ≤ k) :
    dispatch f op s vs = dispatch g op s vs ∧ (dispatch f op s vs).1.clock ≤ s.clock := by
  simp only [dispatch]
  split
  · split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split <;> try exact ⟨rfl,Nat.le_refl _⟩
    rename_i env e _ nz
    exact ⟨(call e (decClock s) env (by simp [decClock]; omega)).1,
      Nat.le_trans (call e (decClock s) env (by simp [decClock]; omega)).2 (Nat.sub_le _ _)⟩
  · unfold applyOp
    split <;> exact ⟨rfl,Nat.le_refl _⟩

theorem layerAgree {f g : Recur α} {k : Nat}
    (call : ∀ e s env, s.clock < k → f e s env = g e s env ∧ (f e s env).1.clock ≤ s.clock) :
    ∀ e, Agree k (layer f e) (layer g e) := by
  refine Expr.rec (motive_1 := fun e => Agree k (layer f e) (layer g e))
    (motive_2 := fun es => ∀ e ∈ es, Agree k (layer f e) (layer g e))
    (motive_3 := fun _ => True) (motive_4 := fun _ => True) (motive_5 := fun _ => True)
    ?lit ?raise ?con ?var ?app ?fn ?log ?ifE ?letE ?letrec (by simp) (fun _ _ h t => List.forall_mem_cons.mpr ⟨h,t⟩)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  all_goals intro; unfold Agree; intros; rw [layer,layer]
  case raise ih s env le => exact thenAgree (ih s env le) fun _ _ _ => ⟨rfl,Nat.le_refl _⟩
  case log ih jh s env le =>
    refine thenAgree (ih s env le) fun t v lt => ?_
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact jh t env (Nat.le_trans lt le)
    · exact ⟨rfl,Nat.le_refl _⟩
  case ifE ih jh kh s env le =>
    refine thenAgree (ih s env le) fun t v lt => ?_
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact jh t env (Nat.le_trans lt le)
    · exact kh t env (Nat.le_trans lt le)
  case con q es ih s env le =>
    have args := seqAgree (f := layer f) (g := layer g) (es := es.reverse)
      (fun x hx => ih x (List.mem_reverse.mp hx)) s env le
    simp only [List.map_reverse] at args
    dsimp only
    split
    · refine thenAgree args fun t vs _ => ?_
      split <;> exact ⟨rfl,Nat.le_refl _⟩
    · exact ⟨rfl,Nat.le_refl _⟩
  case app op es ih s env le =>
    have args := seqAgree (f := layer f) (g := layer g) (es := es.reverse)
      (fun x hx => ih x (List.mem_reverse.mp hx)) s env le
    simp only [List.map_reverse] at args
    simp only [← args.1]
    rcases hv : sequence (es.map (layer f)).reverse s env with ⟨mid,vs|err⟩ <;> simp only [hv] at args ⊢
    · exact (dispatchAgree call op vs mid (Nat.le_trans args.2 le)).imp_right (Nat.le_trans · args.2)
    · exact ⟨trivial,args.2⟩
  case letE x bound body left right s env le =>
    obtain ⟨eq,less⟩ := left s env le
    simp only [← eq]
    rcases hv : layer f bound s env with ⟨mid,v|err⟩ <;> simp only [hv] at less ⊢
    · exact (right mid _ (Nat.le_trans less le)).imp_right (Nat.le_trans · less)
    · exact ⟨trivial,less⟩
  case letrec fs body _ ih s env le =>
    dsimp only
    split <;> first | exact ih _ _ le | exact ⟨rfl,Nat.le_refl _⟩
  all_goals first | exact ⟨rfl,Nat.le_refl _⟩ | dsimp only; split <;> exact ⟨rfl,Nat.le_refl _⟩

theorem unfoldClock (s : State α) (e : Expr) (env : Env) :
    evalOne e s env = layer evalOne e s env ∧ (evalOne e s env).1.clock ≤ s.clock := by
  induction k : s.clock using Nat.strongRecOn generalizing s e env
  rename_i n ih
  subst n
  rw [evalOne]
  refine layerAgree (k := s.clock) ?_ e s env (Nat.le_refl _)
  intro b t ρ lt
  simpa only [dite_eq_left lt] using And.intro (Eq.refl (evalOne b t ρ)) (ih _ lt t b ρ rfl).2

theorem evalFixed : (evalOne : Recur α) = layer evalOne :=
  funext fun e => funext fun s => funext fun env => (unfoldClock s e env).1

theorem listClock (s : State α) (env : Env) (es : List Expr) :
    (evaluate s env es).1.clock ≤ s.clock :=
  (seqAgree (f := evalOne) (g := evalOne) (es := es)
    (fun e _ t ρ _ => ⟨rfl,(unfoldClock t e ρ).2⟩) s env (Nat.le_refl _)).2

theorem evalApp (op es) (s : State α) (env : Env) :
    evalOne (.app op es) s env =
      match evaluate s env es.reverse with
      | (t,.err err) => (t,.err err)
      | (t,.val vs) => dispatch evalOne op t vs := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed,evaluate,List.map_reverse]
  rfl

theorem evalCon (q es) (s : State α) (env : Env) :
    evalOne (.con q es) s env =
      if conCheck env.c q es.length then
        andThen (evaluate s env es.reverse) fun t vs =>
          match buildConv env.c q vs.reverse with
          | none => (t,.err (.abort .typeError))
          | some v => (t,.val v)
      else (s,.err (.abort .typeError)) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed,evaluate,List.map_reverse]
  rfl

theorem evalRaise (e) (s : State α) (env : Env) :
    evalOne (.raise e) s env = andThen (evalOne e s env) fun t v => (t,.err (.raise v)) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]

theorem evalLog (op a b) (s : State α) (env : Env) :
    evalOne (.log op a b) s env = andThen (evalOne a s env) fun t v =>
      match asBool v with
      | none => (t,.err (.abort .typeError))
      | some x => if op.more x then evalOne b t env else (t,.val v) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rfl

theorem evalIf (a b e) (s : State α) (env : Env) :
    evalOne (.ifE a b e) s env = andThen (evalOne a s env) fun t v =>
      match asBool v with
      | none => (t,.err (.abort .typeError))
      | some x => if x then evalOne b t env else evalOne e t env := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rfl

end Hol2Lean.CakeML.Ref
