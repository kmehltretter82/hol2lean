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

mutual
/-- Declarations agree if all expressions in them do. -/
theorem decAgree {f g : Recur α} {k : Nat} (h : ∀ e, Agree k (f e) (g e)) :
    ∀ d, Agree k (runDec f d) (runDec g d)
  | .letD _ p e => fun s env le => by
    simp only [runDec]
    split
    · refine thenAgree (h e s env le) fun t v _ => ?_
      split <;> exact ⟨rfl,Nat.le_refl _⟩
    · exact ⟨rfl,Nat.le_refl _⟩
  | .letrecD .. | .typeD .. | .envD _ | .openD .. => fun _ _ _ => by
    simp only [runDec]
    split <;> exact ⟨by trivial,Nat.le_refl _⟩
  | .abbrevD .. | .exnD .. => fun _ _ _ => by simp only [runDec]; exact ⟨trivial,Nat.le_refl _⟩
  | .modD m ds => fun s env le => by
    simp only [runDec]
    exact thenAgree (decsAgree h ds s env le) fun _ _ _ => ⟨rfl,Nat.le_refl _⟩
  | .localD a b => fun s env le => by
    simp only [runDec]
    exact thenAgree (decsAgree h a s env le) fun t _ lt => decsAgree h b t _ (Nat.le_trans lt le)

theorem decsAgree {f g : Recur α} {k : Nat} (h : ∀ e, Agree k (f e) (g e)) :
    ∀ ds, Agree k (runDecs f ds) (runDecs g ds)
  | [] => fun _ _ _ => by simp only [runDecs]; exact ⟨trivial,Nat.le_refl _⟩
  | d::ds => fun s env le => by
    simp only [runDecs]
    refine thenAgree (decAgree h d s env le) fun t first lt => ?_
    exact thenAgree (decsAgree h ds t _ (Nat.le_trans lt le)) fun _ _ _ => ⟨rfl,Nat.le_refl _⟩
end

section
variable {f g : Recur α} {k : Nat}
  (call : ∀ e s env, s.clock < k → f e s env = g e s env ∧ (f e s env).1.clock ≤ s.clock)
include call

theorem forceAgree (s : State α) (vs) (le : s.clock ≤ k) :
    force f s vs = force g s vs ∧ (force f s vs).1.clock ≤ s.clock := by
  unfold force
  split
  · exact ⟨rfl,Nat.le_refl _⟩
  · split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split <;> try exact ⟨rfl,Nat.le_refl _⟩
    refine (thenAgree (call _ _ _ (by simp [decClock]; omega)) fun t v _ => ?_).imp_right
      (Nat.le_trans · (Nat.sub_le _ _))
    split <;> exact ⟨rfl,Nat.le_refl _⟩
  · exact ⟨rfl,Nat.le_refl _⟩

omit call in
theorem callClock (vs) (s : State α) : (callEval vs s).1.clock = s.clock := by
  unfold callEval
  split <;> first | rfl | split <;> rfl

theorem evalAgree (s : State α) (vs) (le : s.clock ≤ k) :
    runEval f s vs = runEval g s vs ∧ (runEval f s vs).1.clock ≤ s.clock := by
  unfold runEval
  split
  · exact ⟨rfl,Nat.le_refl _⟩
  · refine thenAgree ⟨rfl,Nat.le_of_eq (callClock vs s)⟩ fun t r lt => ?_
    rcases r with v | ⟨env,ds⟩
    · exact ⟨rfl,Nat.le_refl _⟩
    · dsimp only
      split
      · exact ⟨rfl,Nat.le_refl _⟩
      · obtain ⟨same,less⟩ := decsAgree (k := (decClock t).clock)
          (fun e u ρ hu => call e u ρ (by simp [decClock] at hu; omega)) ds (decClock t) env (Nat.le_refl _)
        rw [← same]
        have less := Nat.le_trans less (Nat.sub_le _ _)
        generalize runDecs f ds (decClock t) env = out at less
        rcases out with ⟨u,inner|x|a⟩
        · dsimp only
          split <;> exact ⟨rfl,less⟩
        · exact ⟨rfl,less⟩
        · exact ⟨rfl,less⟩

theorem dispatchAgree (op vs) (s : State α) (le : s.clock ≤ k) :
    dispatch f op s vs = dispatch g op s vs ∧ (dispatch f op s vs).1.clock ≤ s.clock := by
  simp only [dispatch]
  split
  · split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split <;> try exact ⟨rfl,Nat.le_refl _⟩
    rename_i env e _ nz
    exact ⟨(call e (decClock s) env (by simp [decClock]; omega)).1,
      Nat.le_trans (call e (decClock s) env (by simp [decClock]; omega)).2 (Nat.sub_le _ _)⟩
  · split
    · exact forceAgree call s _ le
    · split
      · exact evalAgree call s _ le
      · split
        · split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split <;> exact ⟨rfl,Nat.le_refl _⟩
        · unfold applyOp
          split <;> exact ⟨rfl,Nat.le_refl _⟩
end

theorem raiseAgree {a b : State α × Result A Val} {p q : State α → Val → State α × Result A Val}
    {n : Nat} (h : a = b ∧ a.1.clock ≤ n)
    (rest : ∀ s v, s.clock ≤ n → p s v = q s v ∧ (p s v).1.clock ≤ s.clock) :
    raiseOr a p = raiseOr b q ∧ (raiseOr a p).1.clock ≤ n := by
  obtain ⟨rfl,le⟩ := h
  rcases a with ⟨s,v|v|e⟩
  · exact ⟨rfl,le⟩
  · exact (rest s v le).imp_right (Nat.le_trans · le)
  · exact ⟨rfl,le⟩

section
variable {f g : Recur α} {k : Nat}
  (call : ∀ e s env, s.clock < k → f e s env = g e s env ∧ (f e s env).1.clock ≤ s.clock)
include call

-- The linter misses uses through the mutual recursion.
set_option linter.unusedSectionVars false in
mutual
theorem layerAgree : ∀ e, Agree k (layer f e) (layer g e)
  | .lit _ | .fn .. => fun _ _ _ => by rw [layer,layer]; exact ⟨rfl,Nat.le_refl _⟩
  | .var _ => fun _ _ _ => by rw [layer,layer]; dsimp only; split <;> exact ⟨rfl,Nat.le_refl _⟩
  | .raise e => fun s env le => by
    rw [layer,layer]
    exact thenAgree (layerAgree e s env le) fun _ _ _ => ⟨rfl,Nat.le_refl _⟩
  | .con q es => fun s env le => by
    have args := seqAgree (f := layer f) (g := layer g) (es := es.reverse)
      (fun x hx => argsAgree es x (List.mem_reverse.mp hx)) s env le
    simp only [List.map_reverse] at args
    rw [layer,layer]
    dsimp only
    split
    · refine thenAgree args fun t vs _ => ?_
      split <;> exact ⟨rfl,Nat.le_refl _⟩
    · exact ⟨rfl,Nat.le_refl _⟩
  | .app op es => fun s env le => by
    have args := seqAgree (f := layer f) (g := layer g) (es := es.reverse)
      (fun x hx => argsAgree es x (List.mem_reverse.mp hx)) s env le
    simp only [List.map_reverse] at args
    rw [layer,layer]
    simp only [← args.1]
    rcases hv : sequence (es.map (layer f)).reverse s env with ⟨mid,vs|err⟩ <;> simp only [hv] at args ⊢
    · exact (dispatchAgree call op vs mid (Nat.le_trans args.2 le)).imp_right (Nat.le_trans · args.2)
    · exact ⟨trivial,args.2⟩
  | .log op a b => fun s env le => by
    rw [layer,layer]
    refine thenAgree (layerAgree a s env le) fun t v lt => ?_
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact layerAgree b t env (Nat.le_trans lt le)
    · exact ⟨rfl,Nat.le_refl _⟩
  | .ifE a b c => fun s env le => by
    rw [layer,layer]
    refine thenAgree (layerAgree a s env le) fun t v lt => ?_
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact layerAgree b t env (Nat.le_trans lt le)
    · exact layerAgree c t env (Nat.le_trans lt le)
  | .letE x bound body => fun s env le => by
    obtain ⟨eq,less⟩ := layerAgree bound s env le
    rw [layer,layer]
    simp only [← eq]
    rcases hv : layer f bound s env with ⟨mid,v|err⟩ <;> simp only [hv] at less ⊢
    · exact (layerAgree body mid _ (Nat.le_trans less le)).imp_right (Nat.le_trans · less)
    · exact ⟨trivial,less⟩
  | .letrec fs body => fun s env le => by
    rw [layer,layer]
    dsimp only
    split <;> first | exact layerAgree body _ _ le | exact ⟨rfl,Nat.le_refl _⟩
  | .mat e rows => fun s env le => by
    rw [layer,layer]
    refine thenAgree (layerAgree e s env le) fun t v lt => ?_
    split
    · exact rowsAgree rows _ _ t env (Nat.le_trans lt le)
    · exact ⟨rfl,Nat.le_refl _⟩
  | .handle e rows => fun s env le => by
    rw [layer,layer]
    refine raiseAgree (layerAgree e s env le) fun t v lt => ?_
    split
    · exact rowsAgree rows _ _ t env (Nat.le_trans lt le)
    · exact ⟨rfl,Nat.le_refl _⟩
  | .typed e _ | .located e _ => by rw [layer,layer]; exact layerAgree e
  | .openE path e => fun s env le => by
    rw [layer,layer]
    dsimp only
    split <;> first | exact layerAgree e s _ le | exact ⟨rfl,Nat.le_refl _⟩
  | .assert e shape => fun s env le => by
    rw [layer,layer]
    refine thenAgree (layerAgree e s env le) fun t v lt => ?_
    split <;> exact ⟨rfl,Nat.le_refl _⟩

theorem argsAgree : ∀ es : List Expr, ∀ e ∈ es, Agree k (layer f e) (layer g e)
  | [] => nofun
  | e::es => List.forall_mem_cons.mpr ⟨layerAgree e,argsAgree es⟩

theorem rowsAgree : ∀ rows v x, Agree k (layerRows f rows v x) (layerRows g rows v x)
  | [], _, _ => fun _ _ _ => by rw [layerRows,layerRows]; exact ⟨rfl,Nat.le_refl _⟩
  | (p,none,body)::rows, v, x => fun s env le => by
    rw [layerRows,layerRows]
    dsimp only
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact rowsAgree rows v x s env le
    · exact ⟨rfl,Nat.le_refl _⟩
    · exact layerAgree body s _ le
  | (p,some guard,body)::rows, v, x => fun s env le => by
    rw [layerRows,layerRows]
    dsimp only
    split <;> first | exact ⟨rfl,Nat.le_refl _⟩ | split
    · exact rowsAgree rows v x s env le
    · exact ⟨rfl,Nat.le_refl _⟩
    · refine thenAgree (layerAgree guard s _ le) fun t w lt => ?_
      split
      · exact layerAgree body t _ (Nat.le_trans lt le)
      · split
        · exact rowsAgree rows v x t env (Nat.le_trans lt le)
        · exact ⟨rfl,Nat.le_refl _⟩
      · exact ⟨rfl,Nat.le_refl _⟩
end
end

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

theorem evalMat (e rows) (s : State α) (env : Env) :
    evalOne (.mat e rows) s env = andThen (evalOne e s env) fun t v =>
      if canMatch env.c t.refs (rows.map Prod.fst) v then
        evalRows rows v bindExn t env
      else (t,.err (.abort .typeError)) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rfl

theorem evalHandle (e rows) (s : State α) (env : Env) :
    evalOne (.handle e rows) s env = raiseOr (evalOne e s env) fun t v =>
      if canMatch env.c t.refs (rows.map Prod.fst) v then evalRows rows v v t env
      else (t,.err (.abort .typeError)) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rfl

theorem evalTyped (e t) (s : State α) (env : Env) : evalOne (.typed e t) s env = evalOne e s env := by
  rw [(unfoldClock s _ _).1,layer,← evalFixed]

theorem evalLocated (e l) (s : State α) (env : Env) : evalOne (.located e l) s env = evalOne e s env := by
  rw [(unfoldClock s _ _).1,layer,← evalFixed]

theorem evalOpen (path e) (s : State α) (env : Env) : evalOne (.openE path e) s env =
    match openEnv path env with
    | none => (s,.err (.abort .typeError))
    | some inner => evalOne e s (extendEnv inner env) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]
  rfl

theorem evalAssert (e shape) (s : State α) (env : Env) : evalOne (.assert e shape) s env =
    andThen (evalOne e s env) fun t v =>
      if checkShape env.c shape v then (t,.val v) else (t,.err (.abort .typeError)) := by
  rw [(unfoldClock s _ _).1,layer]
  simp only [← evalFixed]

theorem rowsNil (v x) (s : State α) (env : Env) : evalRows [] v x s env = (s,.err (.raise x)) := by
  rw [evalRows,layerRows]

theorem rowsPlain (p body rows v x) (s : State α) (env : Env) :
    evalRows ((p,none,body)::rows) v x s env =
      if (patNames p).Nodup then
        match pmatch env.c s.refs p v [] with
        | .miss => evalRows rows v x s env
        | .wrong => (s,.err (.abort .typeError))
        | .hit b => evalOne body s (extend b env)
      else (s,.err (.abort .typeError)) := by
  rw [evalRows,layerRows]
  simp only [← evalFixed]
  rfl

theorem rowsGuard (p guard body rows v x) (s : State α) (env : Env) :
    evalRows ((p,some guard,body)::rows) v x s env =
      if (patNames p).Nodup then
        match pmatch env.c s.refs p v [] with
        | .miss => evalRows rows v x s env
        | .wrong => (s,.err (.abort .typeError))
        | .hit b => andThen (evalOne guard s (extend b env)) fun t w =>
          match asBool w with
          | some true => evalOne body t (extend b env)
          | some false =>
            if canMatch env.c t.refs (rows.map Prod.fst) v then evalRows rows v x t env
            else (t,.err (.abort .typeError))
          | none => (t,.err (.abort .typeError))
      else (s,.err (.abort .typeError)) := by
  rw [evalRows,layerRows]
  simp only [← evalFixed]
  rfl

theorem rowsClock (rows v x) (s : State α) (env : Env) : (evalRows rows v x s env).1.clock ≤ s.clock :=
  (rowsAgree (f := evalOne) (g := evalOne) (k := s.clock + 1)
    (fun e t ρ _ => ⟨rfl,(unfoldClock t e ρ).2⟩) rows v x s env (Nat.le_succ _)).2

end Hol2Lean.CakeML.Ref
