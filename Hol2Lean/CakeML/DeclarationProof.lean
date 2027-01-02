import Hol2Lean.CakeML.ProgramTable
import Hol2Lean.CakeML.ReferenceEvaluation

/- Certificates for the typing rules, the evaluation and the invariant of
   declarations, and for HOL4's theorem that they preserve types. -/
namespace Hol2Lean.CakeML.Ref.Article.Programs.Facts
open Candle Candle.Faithful Store Environment

private def compute := "repeat' first | rfl | apply And.intro | intro"

theorem rowChecks (r : Names (Nat × Stamp)) (rows : Rows) : (∀ row ∈ rows, checkRow r row) =
    Lib.every (Lib.uncurry fun _ => Lib.uncurry fun g e => optionAll (checkCtors r) g ∧ checkCtors r e) rows := by
  refine propext (forall_congr' fun ⟨_,g,_⟩ => imp_congr_right fun _ => and_congr_left fun _ => ?_)
  cases g <;> simp [optionAll]

theorem ctorNames (cs : List (MLString × List AstTy)) : List.foldr
    (Lib.uncurry fun n _ xs => Lib.cond True (n::xs) xs) [] cs = cs.map Prod.fst := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (ite_eq_left trivial).trans (congrArg (c.1 :: ·) ih)

/-- A list with one declaration behaves like the declaration. -/
theorem oneDec (s : State α) (env : Env) (d : Dec) : evaluateDecs s env [d] = runDec evalOne d s env := by
  simp only [evaluateDecs,runDecs]
  rcases runDec evalOne d s env with ⟨t,v | e⟩
  · simp only [andThen,extendEnvEmpty]
  · rfl

theorem moreDecs (s : State α) (env : Env) (d e : Dec) (ds : List Dec) : evaluateDecs s env (d::e::ds) =
    Lib.pairCase (evaluateDecs s env [d]) fun t r => resultCase r
      (fun first => Lib.pairCase (evaluateDecs t (extendEnv first env) (e::ds)) fun u r => (u,combine first r))
      fun x => (t,.err x) := by
  rw [oneDec]
  simp only [evaluateDecs,runDecs.eq_2 evalOne d]
  rcases runDec evalOne d s env with ⟨t,first | x⟩
  · simp only [andThen,Lib.pairCase,resultCase]
    rcases runDecs evalOne (e::ds) t (extendEnv first env) with ⟨u,rest | x⟩ <;> rfl
  · rfl

theorem letDec (s : State α) (env : Env) (l p e) : evaluateDecs s env [.letD l p e] =
    Lib.cond ((patNames p).Nodup ∧ checkCtors env.c e)
      (Lib.pairCase (evaluate s env [e]) fun t r => resultCase r
        (fun vs => (t,matchCase (pmatch env.c t.refs p (Lib.hd vs) []) (.err (.raise bindExn)) (.err (.abort .typeError))
          fun b => .val ⟨fromList b,nsEmpty⟩))
        fun x => (t,.err x))
      (s,.err (.abort .typeError)) := by
  rw [oneDec,single]
  simp only [runDec]
  by_cases ok : (patNames p).Nodup ∧ checkCtors env.c e
  · rw [ite_eq_left ok,Lib.cond,ite_eq_left ok]
    rcases evalOne e s env with ⟨t,v | x⟩
    · simp only [andThen,listResult,Lib.pairCase,resultCase,Lib.hd]
      cases pmatch env.c t.refs p v [] <;> rfl
    · rfl
  · rw [ite_eq_right ok,Lib.cond,ite_eq_right ok]

theorem letrecDec (s : State α) (env : Env) (l fs) : evaluateDecs s env [.letrecD l fs] =
    (s,Lib.cond ((fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs, checkCtors env.c f.2.2)
      (.val ⟨buildRecEnv fs env nsEmpty,nsEmpty⟩) (.err (.abort .typeError))) := by
  rw [oneDec]
  simp only [runDec,Lib.cond]
  split <;> rfl

theorem typeDec (s : State α) (env : Env) (l ts) : evaluateDecs s env [.typeD l ts] =
    Lib.cond (∀ t ∈ ts, distinctCtors t)
      (setNextType (fun _ => s.nextType + ts.length) s,.val ⟨nsEmpty,buildTypes s.nextType ts⟩)
      (s,.err (.abort .typeError)) := by
  rw [oneDec]
  by_cases ok : ∀ t ∈ ts, distinctCtors t
  · rw [Lib.cond,ite_eq_left ok]
    simp only [runDec]
    exact ite_eq_left ok
  · rw [Lib.cond,ite_eq_right ok]
    simp only [runDec]
    exact ite_eq_right ok

theorem envDec (s : State α) (env : Env) (x) : evaluateDecs s env [.envD x] =
    Lib.optionCase (declareEnv s.evalState env) (s,.err (.abort .typeError)) fun p => Lib.pairCase p fun v es =>
      (setEvalState (fun _ => es) s,.val ⟨nsSing x v,nsEmpty⟩) := by
  rw [oneDec]
  simp only [runDec]
  rcases declareEnv s.evalState env with _ | ⟨_,_⟩ <;> rfl

theorem openDec (s : State α) (env : Env) (l path) : evaluateDecs s env [.openD l path] =
    Lib.optionCase (openEnv path env) (s,.err (.abort .typeError)) fun inner => (s,.val inner) := by
  rw [oneDec]
  simp only [runDec]
  cases openEnv path env <;> rfl

theorem modDec (s : State α) (env : Env) (m ds) : evaluateDecs s env [.modD m ds] =
    Lib.pairCase (evaluateDecs s env ds) fun t r =>
      (t,resultCase r (fun inner => .val ⟨nsLift m inner.v,nsLift m inner.c⟩) .err) := by
  rw [oneDec]
  simp only [runDec,evaluateDecs]
  rcases runDecs evalOne ds s env with ⟨_,_ | _⟩ <;> rfl

theorem localDec (s : State α) (env : Env) (a b) : evaluateDecs s env [.localD a b] =
    Lib.pairCase (evaluateDecs s env a) fun t r =>
      resultCase r (fun hidden => evaluateDecs t (extendEnv hidden env) b) fun x => (t,.err x) := by
  rw [oneDec]
  simp only [runDec,evaluateDecs]
  rcases runDecs evalOne a s env with ⟨_,_ | _⟩ <;> rfl

theorem signatureEq (c : Ctors) (i : Nat) : signature c i = Lib.comprehension fun e => (e,
    ∃ cn n pos xs ts, e = (cn,n,pos,xs,ts) ∧ flookup c (.typeStamp cn n pos) = some (xs,ts,i)) := by
  have sets {A : Type} (p : A → Prop) : Lib.comprehension (fun x => (x,p x)) = p := funext fun x => propext
    ⟨fun ⟨_,h⟩ => by obtain ⟨rfl,h⟩ := Prod.mk.inj h; exact cast h trivial,
      fun h => ⟨x,congrArg (Prod.mk x) (eq_true h).symm⟩⟩
  rw [sets]
  exact funext fun ⟨cn,n,pos,xs,ts⟩ => propext
    ⟨fun h => ⟨cn,n,pos,xs,ts,rfl,h⟩,fun ⟨_,_,_,_,_,e,h⟩ => by cases e; exact h⟩

theorem decsSound {α : Type u} {s t : State α} {env ds r x c m g is o} (run : evaluateDecs s env ds = (t,r))
    (typed : TypedDecs x g ds is o) (inv : Invariant s env c m is g) : ∃ d f, weakCT d c ∧ keepsTypes is c d ∧
    subset (diff (idsOf d) (idsOf c)) is ∧ storeTypeExtension m f ∧
    resultCase r (fun inner => typeEnv Has d f inner o ∧ Invariant t (extendEnv inner env) d f Lib.empty (extendTypes o g))
      fun e => errCase e (fun v => Has 0 d f v Texn ∧ Invariant t env d f Lib.empty g)
        fun a => abortCase a False True fun _ => True := by
  have ok := typed.sound inv
  rw [show runDecs evalOne ds s env = (t,r) from run] at ok
  have fewer {d f} (grown : Grows is c d m f) : subset (diff (idsOf d) (idsOf c)) is :=
    fun i h => (grown.fresh i h.1).resolve_left h.2
  cases ok with
  | bound d f grown typed inv => exact ⟨d,f,grown.ctors,grown.keeps,fewer grown,grown.store,typed,inv⟩
  | raised d f grown typed inv => exact ⟨d,f,grown.ctors,grown.keeps,fewer grown,grown.store,typed,inv⟩
  | @stopped _ a d f grown ne =>
    refine ⟨d,f,grown.ctors,grown.keeps,fewer grown,grown.store,?_⟩
    cases a with
    | typeError => exact ne rfl
    | timeout => trivial
    | ffi => trivial

private def proofs : List (String × String) := [
  ("tscheme_inst_def",compute),
  ("tenv_add_tvs_def",compute),
  ("type_pe_determ_def",compute),
  ("check_ctor_tenv_def",compute),
  ("build_ctor_tenv_def",compute),
  ("tenvLift_def",compute),
  ("type_d_rules","exact ⟨fun _ _ _ _ _ _ _ _ ⟨a,b,c,d,e⟩ => .poly a b c d e,fun _ _ _ _ _ _ _ ⟨a,b,c,d⟩ => .mono a b c d,
    fun _ _ _ _ _ _ ⟨a,b⟩ => .letrecD (typedFunsIff.mpr a) fun x m cs t => b x m cs (typedFunsIff.mp t),
    fun _ _ _ _ _ _ ⟨a,b,c,d,e⟩ => by subst e; exact .typeD a b c d,
    fun _ _ _ _ _ _ ⟨a,b,c⟩ => .abbrevD a b c,fun _ _ _ _ _ ⟨a,b⟩ => .exnD a b,fun _ _ _ _ _ a => .openD a,
    fun _ _ _ _ _ _ a => .modD a,fun _ _ _ _ _ _ _ _ ⟨a,b,c⟩ => .localD a b c,
    fun _ _ _ => .nil,fun _ _ _ _ _ _ _ _ ⟨a,b,c⟩ => .cons a b c⟩"),
  ("type_d_ind","rintro P Q ⟨poly,mono,letrecD,typeD,abbrevD,exnD,openD,modD,localD,nil,cons⟩
  have ds (x) : ∀ {g ds is o}, TypedDecs x g ds is o → Q x g ds is o := fun t => TypedDecs.rec
    (motive_1 := fun g d is o _ => P x g d is o) (motive_2 := fun g ds is o _ => Q x g ds is o)
    (fun a b c d e => poly _ _ _ _ _ _ _ _ ⟨a,b,c,d,e⟩) (fun a b c d => mono _ _ _ _ _ _ _ ⟨a,b,c,d⟩)
    (fun a b => letrecD _ _ _ _ _ _ ⟨typedFunsIff.mp a,fun x m cs t => b x m cs (typedFunsIff.mpr t)⟩)
    (fun a b c d => typeD _ _ _ _ _ _ ⟨a,b,c,d,rfl⟩) (fun a b c => abbrevD _ _ _ _ _ _ ⟨a,b,c⟩)
    (fun a b => exnD _ _ _ _ _ ⟨a,b⟩) (fun a => openD _ _ _ _ _ a) (fun _ a => modD _ _ _ _ _ _ a)
    (fun _ _ c a b => localD _ _ _ _ _ _ _ _ ⟨a,b,c⟩) (nil _ _ trivial)
    (fun _ _ c a b => cons _ _ _ _ _ _ _ _ ⟨a,b,c⟩) t
  refine ⟨fun x g d is o t => ?_,fun _ _ _ _ _ => ds _⟩
  cases t with
  | poly a b c d e => exact poly _ _ _ _ _ _ _ _ ⟨a,b,c,d,e⟩
  | mono a b c d => exact mono _ _ _ _ _ _ _ ⟨a,b,c,d⟩
  | letrecD a b => exact letrecD _ _ _ _ _ _ ⟨typedFunsIff.mp a,fun x m cs t => b x m cs (typedFunsIff.mpr t)⟩
  | typeD a b c d => exact typeD _ _ _ _ _ _ ⟨a,b,c,d,rfl⟩
  | abbrevD a b c => exact abbrevD _ _ _ _ _ _ ⟨a,b,c⟩
  | exnD a b => exact exnD _ _ _ _ _ ⟨a,b⟩
  | openD a => exact openD _ _ _ _ _ a
  | modD a => exact modD _ _ _ _ _ _ (ds _ a)
  | localD a b c => exact localD _ _ _ _ _ _ _ _ ⟨ds _ a,ds _ b,c⟩"),
  ("type_d_cases","refine ⟨fun x g d is o => propext ⟨fun h => ?_,?_⟩,fun x g ds is o => propext ⟨fun h => ?_,?_⟩⟩
  · cases h with
    | poly a b c d e => exact .inl ⟨_,_,_,_,_,_,rfl,rfl,rfl,a,b,c,d,e⟩
    | mono a b c d => exact .inr (.inl ⟨_,_,_,_,_,rfl,rfl,rfl,a,b,c,d⟩)
    | letrecD a b => exact .inr (.inr (.inl ⟨_,_,_,_,rfl,rfl,rfl,typedFunsIff.mp a,
        fun x m cs t => b x m cs (typedFunsIff.mpr t)⟩))
    | typeD a b c d => exact .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,rfl,rfl,a,b,c,d,rfl⟩)))
    | abbrevD a b c => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,rfl,rfl,a,b,c⟩))))
    | exnD a b => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,rfl,rfl,a,b⟩)))))
    | openD a => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,rfl,a⟩))))))
    | modD a => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,rfl,a⟩)))))))
    | localD a b c => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,_,_,rfl,rfl,a,b,c⟩)))))))
  · rintro (⟨_,_,_,_,_,_,rfl,rfl,rfl,a,b,c,d,e⟩ | ⟨_,_,_,_,_,rfl,rfl,rfl,a,b,c,d⟩ | ⟨_,_,_,_,rfl,rfl,rfl,a,b⟩ |
      ⟨_,_,_,_,rfl,rfl,rfl,a,b,c,d,rfl⟩ | ⟨_,_,_,_,rfl,rfl,rfl,a,b,c⟩ | ⟨_,_,_,rfl,rfl,rfl,a,b⟩ | ⟨_,_,rfl,rfl,a⟩ |
      ⟨_,_,_,rfl,rfl,a⟩ | ⟨_,_,_,_,_,rfl,rfl,a,b,c⟩)
    · exact .poly a b c d e
    · exact .mono a b c d
    · exact .letrecD (typedFunsIff.mpr a) fun x m cs t => b x m cs (typedFunsIff.mp t)
    · exact .typeD a b c d
    · exact .abbrevD a b c
    · exact .exnD a b
    · exact .openD a
    · exact .modD a
    · exact .localD a b c
  · cases h with
    | nil => exact .inl ⟨rfl,rfl,rfl,trivial⟩
    | cons a b c => exact .inr ⟨_,_,_,_,_,_,rfl,rfl,rfl,a,b,c⟩
  · rintro (⟨rfl,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,rfl,rfl,rfl,a,b,c⟩)
    · exact .nil
    · exact .cons a b c"),
  ("check_exp_constructors_def","refine ⟨fun _ _ => propext (checkRaise _),
    fun _ _ _ => (propext (checkHandle _ _)).trans (congrArg (And _) (rowChecks _ _)),fun _ _ => eq_true (checkLit _),
    fun _ _ _ => propext (checkCon _ _),fun _ _ => eq_true (checkVar _),fun _ _ _ => propext (checkFn _ _),
    fun _ _ _ => propext (checkApp _ _),fun _ _ _ _ => propext (checkLog _ _ _),
    fun _ _ _ _ => propext ((checkIf _ _ _).trans and_assoc),
    fun _ _ _ => (propext (checkMat _ _)).trans (congrArg (And _) (rowChecks _ _)),
    fun _ _ _ _ => propext (checkLet _ _ _),fun _ _ _ => propext (checkRec _ _),fun _ _ _ => propext (checkTyped _ _),
    fun _ _ _ => propext (checkLocated _ _),fun path r e => ?_,fun _ _ _ => propext (checkAssert _ _)⟩
  refine (propext (checkOpen _ _)).trans ?_
  cases nsOpen path r <;> simp [Lib.optionCase]"),
  ("check_dup_ctors_def","exact fun _ _ cs => congrArg List.Nodup (ctorNames cs).symm"),
  ("build_constrs_def",compute),
  ("build_tdefs_def",compute),
  ("combine_dec_result_def","intro env r; cases r <;> rfl"),
  ("declare_env_def","intro es env; cases es <;> rfl"),
  ("evaluate_decs_def","exact ⟨fun _ _ => rfl,fun _ _ _ _ _ => moreDecs _ _ _ _ _,fun _ _ _ _ _ => letDec _ _ _ _ _,
    fun _ _ _ _ => letrecDec _ _ _ _,fun _ _ _ _ => typeDec _ _ _ _,fun _ _ _ _ _ _ => oneDec _ _ _,
    fun _ _ _ => envDec _ _ _,fun _ _ _ _ _ => oneDec _ _ _,fun _ _ _ _ => openDec _ _ _ _,
    fun _ _ _ _ => modDec _ _ _ _,fun _ _ _ _ => localDec _ _ _ _⟩"),
  ("datatype_signature_def","exact signatureEq"),
  ("preserves_datatype_signatures_def",compute),
  ("consistent_ctMap_def",compute),
  ("type_sound_invariant_def","exact fun _ _ _ _ _ _ => propext
    ⟨fun h => ⟨h.types,h.ctors,h.stamps,h.values,h.store⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩"),
  ("decs_type_sound","exact fun _ _ _ _ _ _ _ _ _ _ _ ⟨run,typed,inv⟩ => decsSound run typed inv")]

set_option linter.all false in
set_option Elab.async false in
open Lean in
run_cmd do
  let T ← ofExcept checkedTable
  for x in [progTyping,progRuntime,progEvaluation,progInvariants,progDeclarations] do Statements.proveAll x T proofs

end Hol2Lean.CakeML.Ref.Article.Programs.Facts
