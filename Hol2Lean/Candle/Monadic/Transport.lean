import Hol2Lean.Candle.Synth.Statement

namespace Hol2Lean.Candle.Monadic
open Faithful Standard
open Synth (H_type H_term h_has_type h_typeof h_term_ok h_type_ok h_TYPE_SUBST h_equation)

/- The generated symbols and the existing model have different types.
   Reflect typing in both directions. The choice of dest_var on non-variable
   inputs is never needed. -/

def readType : H_type → HolType :=
  Synth.typeFold HolType.tyvar (fun n _ args => .tyapp n args)

def readTerm : H_term → Term
  | .Var n a => .var n (readType a)
  | .Const n a => .const n (readType a)
  | .Comb f x => .comb (readTerm f) (readTerm x)
  | .Abs v b => .abs (readTerm v) (readTerm b)

@[simp] theorem readVar (x) : readType (.Tyvar x) = .tyvar x := rfl
@[simp] theorem readApp (n l) : readType (.Tyapp n l) = .tyapp n (l.map readType) :=
  congrArg (HolType.tyapp n) (Synth.typesFold_eq _ _ l)

def writeType : HolType → H_type :=
  Faithful.typeFold H_type.Tyvar (fun n _ args => .Tyapp n args)

@[simp] theorem writeApp (n l) : writeType (.tyapp n l) = .Tyapp n (l.map writeType) :=
  congrArg (H_type.Tyapp n) (Faithful.typesFold_eq _ _ l)

@[simp] theorem writeRead : ∀ a, writeType (readType a) = a :=
  Synth.type_induct (fun _ => rfl) fun n l ih => by
    rw [readApp, writeApp, List.map_map]
    exact congrArg (H_type.Tyapp n) ((List.map_congr_left (g := id) ih).trans (List.map_id l))

@[simp] theorem readWrite : ∀ a, readType (writeType a) = a :=
  Faithful.type_induct (fun _ => rfl) fun n l ih => by
    rw [writeApp, readApp, List.map_map]
    exact congrArg (HolType.tyapp n) ((List.map_congr_left (g := id) ih).trans (List.map_id l))

def writeTerm : Term → H_term
  | .var n a => .Var n (writeType a)
  | .const n a => .Const n (writeType a)
  | .comb f x => .Comb (writeTerm f) (writeTerm x)
  | .abs v b => .Abs (writeTerm v) (writeTerm b)

@[simp] theorem writeReadTerm (t) : writeTerm (readTerm t) = t := by
  induction t <;> simp_all [readTerm, writeTerm]

theorem readInj {s t} : readTerm s = readTerm t ↔ s = t :=
  ⟨fun h => (writeReadTerm s).symm.trans ((congrArg writeTerm h).trans (writeReadTerm t)), congrArg _⟩

theorem typeInj {a b} : readType a = readType b ↔ a = b :=
  ⟨fun h => (writeRead a).symm.trans ((congrArg writeType h).trans (writeRead b)), congrArg _⟩

abbrev pairs (f : α → β) := List.map (Prod.map f f)

theorem readLookup (f : α → β) (inj : ∀ {x y}, f x = f y ↔ x = y)
    (v d : α) : ∀ i : List (α × α), f (revAssocd v i d) = revAssocd (f v) (pairs f i) (f d)
  | [] => rfl
  | (x,y)::i => by
    by_cases h : y = v <;> simp [pairs, revAssocd, inj, h, readLookup f inj v d i]

theorem readSubst (i : List (H_type × H_type)) : ∀ a,
    readType (h_TYPE_SUBST i a) = typeSubst (pairs readType i) (readType a) :=
  Synth.type_induct (fun x => by
    rw [h_TYPE_SUBST, readLookup readType typeInj, readVar, ← substVar_eq]; rfl)
    fun x l ih => by
      rw [h_TYPE_SUBST, readApp, readApp, typeSubst, typeSubstListMap, List.map_map, List.map_map]
      exact congrArg (HolType.tyapp x) (List.map_congr_left ih)

theorem readCod : ∀ a, readType (Synth.h_codomain a) = codomain (readType a)
  | .Tyvar _ => rfl
  | .Tyapp n [] | .Tyapp n [_] | .Tyapp n (_::_::_) => by rw [readApp]; rfl

theorem readTypeof : ∀ t, readType (h_typeof t) = typeof (readTerm t)
  | .Var .. | .Const .. => rfl
  | .Comb f _ => (readCod _).trans (congrArg codomain (readTypeof f))
  | .Abs v b => congr (congrArg funTy (readTypeof v)) (readTypeof b)

theorem readEquation (s t) : readTerm (h_equation s t) = equation (readTerm s) (readTerm t) :=
  congrArg (fun a => Term.comb (.comb (equal a) (readTerm s)) (readTerm t)) (readTypeof s)

theorem readTypeOk (ts : TySig) : ∀ a, h_type_ok ts a ↔ TypeOk ts (readType a) :=
  Synth.type_induct (fun n => ⟨fun _ => .var, fun _ => (Synth.Syntax.type_ok_def.1 n ts).mpr trivial⟩)
    fun n l ih => by
      rw [readApp, Synth.Syntax.type_ok_def.2]
      exact ⟨fun h => .app (List.length_map _ |>.symm ▸ (flookup_eq _ _ _).mp h.1)
          fun _ m => (List.mem_map.mp m).elim fun a e => e.2 ▸ (ih a e.1).mp (h.2 a e.1),
        fun | .app ar args => ⟨(flookup_eq _ _ _).mpr (List.length_map _ ▸ ar),
          fun a m => (ih a m).mpr (args _ (List.mem_map.mpr ⟨a,m,rfl⟩))⟩⟩

theorem readHas {t a} (h : h_has_type t a) : HasType (readTerm t) (readType a) :=
  h (fun t a => HasType (readTerm t) (readType a))
    ⟨fun _ _ => .var, fun _ _ => .const, fun _ _ _ _ k => .comb k.1 k.2, fun _ _ _ _ k => .abs k⟩

theorem writeHas : ∀ {t a}, HasType t a → h_has_type (writeTerm t) (writeType a)
  | _, _, .var => Synth.Syntax.has_type_rules.1 _ _
  | _, _, .const => Synth.Syntax.has_type_rules.2.1 _ _
  | _, _, .comb f x => Synth.Syntax.has_type_rules.2.2.1 _ _ _ _ ⟨writeHas f, writeHas x⟩
  | _, _, .abs h => Synth.Syntax.has_type_rules.2.2.2 _ _ _ _ (writeHas h)

theorem readWell {t} : Synth.h_welltyped t ↔ welltyped (readTerm t) :=
  ⟨fun h => h.elim fun _ e => ⟨_,readHas e⟩,
   fun h => h.elim fun a e => ⟨writeType a, writeReadTerm t ▸ writeHas e⟩⟩

abbrev Sig := TySig × FMap MLString H_type

private theorem firstMap (n : MLString) (a : HolType) :
    ∀ xs : List (MLString × H_type), firstBinding xs n (writeType a) =
      firstBinding (xs.map (Prod.map id readType)) n a
  | [] => rfl
  | (_,b)::xs => by
    have eq : writeType a = b ↔ a = readType b :=
      ⟨fun e => (readWrite a).symm.trans (congrArg readType e),
       fun e => (congrArg writeType e).trans (writeRead b)⟩
    simp [firstBinding, firstMap n a xs, eq]

def readSig (s : Sig) : Signature :=
  (s.1, ⟨fun n a => s.2.val n (writeType a), s.2.property.elim fun xs e =>
    ⟨xs.map (Prod.map id readType), funext fun n => funext fun a => e.symm ▸ firstMap n a xs⟩⟩)

theorem readBinding {s : Sig} {n a} (h : flookup s.2 n = some a) :
    (readSig s).2.val n (readType a) :=
  show s.2.val n (writeType (readType a)) from (writeRead a).symm ▸ (flookup_eq s.2 n a).mp h

theorem readStd {s} (h : Synth.h_is_std_sig s) : StdSig (readSig s) :=
  ⟨(flookup_eq _ _ _).mp h.1, (flookup_eq _ _ _).mp h.2.1, readBinding (s := s) h.2.2⟩

private theorem pairsId : ∀ i : TySub, pairs readType (pairs writeType i) = i
  | [] => rfl
  | (x,y) :: i => congr (congrArg List.cons (Prod.ext (readWrite x) (readWrite y))) (pairsId i)

private theorem writeInstance (i : TySub) (a : H_type) (b : HolType) (e : readType a = typeSubst i b) :
    a = h_TYPE_SUBST (pairs writeType i) (writeType b) := by
  apply typeInj.mp
  rw [readSubst, readWrite, e, pairsId]

private theorem handAbs {s v b} : TermOk s (.abs v b) →
    ∃ n a, v = .var n a ∧ TypeOk s.1 a ∧ TermOk s b
  | .abs ha hb => ⟨_,_,rfl,ha,hb⟩

theorem readOk (s : Sig) : ∀ t, h_term_ok s t ↔ TermOk (readSig s) (readTerm t)
  | .Var _ a => ⟨fun h => .var ((readTypeOk s.1 a).mp h),
                  fun | .var h => (readTypeOk s.1 a).mpr h⟩
  | .Const n a =>
    ⟨fun h => (Synth.Syntax.term_ok_def.2.1 s n a |>.mp h).elim fun _ k =>
       .const (readBinding (s := s) k.1) ((readTypeOk _ _).mp k.2.1)
         (k.2.2.elim fun i e => ⟨_,(congrArg readType e).trans (readSubst i _)⟩),
     fun
     | .const h ha ⟨i,e⟩ =>
       (Synth.Syntax.term_ok_def.2.1 s n a).mpr
         ⟨_, (flookup_eq _ _ _).mpr h, (readTypeOk _ _).mpr ha, _,writeInstance i a _ e⟩⟩
  | .Comb f x =>
    ⟨fun h => .comb ((readOk s f).mp h.1) ((readOk s x).mp h.2.1) (readWell.mp h.2.2),
     fun | .comb l r wt => ⟨(readOk s f).mpr l, (readOk s x).mpr r, readWell.mpr wt⟩⟩
  | .Abs v b =>
    ⟨fun h => (Synth.Syntax.term_ok_def.2.2.2 s v b |>.mp h).elim fun _ k =>
       k.elim fun a i =>
         let e := congrArg readTerm i.1
         show TermOk (readSig s) (.abs (readTerm v) (readTerm b)) from
           e.symm ▸ TermOk.abs ((readTypeOk s.1 a).mp i.2.1) ((readOk s b).mp i.2.2),
     fun h => (handAbs (v := readTerm v) (b := readTerm b) h).elim fun n k =>
       k.elim fun a i =>
         let ha := (readTypeOk s.1 (writeType a)).mpr ((readWrite a).symm ▸ i.2.1)
         (Synth.Syntax.term_ok_def.2.2.2 s v b).mpr
           ⟨n,_,(writeReadTerm v).symm.trans (congrArg writeTerm i.1),ha,(readOk s b).mpr i.2.2⟩⟩

end Hol2Lean.Candle.Monadic
