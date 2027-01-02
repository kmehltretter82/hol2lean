import Hol2Lean.CakeML.ShapeSound

/- Soundness for collections, strings, core byte arrays, equality and ConfigGC. -/
namespace Hol2Lean.CakeML.Ref
open Candle Candle.Faithful Store Source.Facts

variable {c : Ctors} {m : StoreTypes} {s : Memory Val} {n : Nat} {t : Ty}

theorem subException (ok : good c) : Has n c m subscriptExn Texn :=
  by refine roll (.con ⟨nofun,?_,?_,ok.2.2.1.2.2.2⟩) <;> trivial

theorem boolValTyped (ok : good c) (b : Bool) : Has n c m (if b then yes else no) Tbool := by
  cases b
  · refine roll (.con ⟨nofun,?_,?_,ok.2.1.2.1⟩) <;> trivial
  · refine roll (.con ⟨nofun,?_,?_,ok.2.1.1⟩) <;> trivial

theorem listToVTyped (ok : good c) (free : checkFree n [] t) :
    ∀ {vs : List Val}, (∀ v ∈ vs, Has n c m v t) → Has n c m (listToV vs) (Tlist t)
  | [], _ =>
    roll (.con (names := [lit "'a"]) (fields := []) ⟨by simpa,rfl,trivial,ok.2.2.2.1⟩)
  | v::vs, h =>
    have ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    roll (.con (names := [lit "'a"]) (fields := [.var (lit "'a"),Tlist (.var (lit "'a"))])
      ⟨by simpa,rfl,by rw [listFields]; exact ⟨hv,listToVTyped ok free hvs,trivial⟩,ok.2.2.2.2.1⟩)

theorem intCanonical (ok : ctOK c) {v : Val} (h : Has n c m v Tint) :
    ∃ i, v = .lit (.int i) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tint) => show ∃ i, v = .lit (.int i) by
    cases canonical (X := expressions) h ok (by simp only [Tint,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem charCanonical (ok : ctOK c) {v : Val} (h : Has n c m v Tchar) :
    ∃ ch, v = .lit (.char ch) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tchar) => show ∃ ch, v = .lit (.char ch) by
    cases canonical (X := expressions) h ok (by simp only [Tchar,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem strCanonical (ok : ctOK c) {v : Val} (h : Has n c m v Tstring) :
    ∃ str, v = .lit (.str str) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tstring) => show ∃ str, v = .lit (.str str) by
    cases canonical (X := expressions) h ok (by simp only [Tstring,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem word8Canonical (ok : ctOK c) {v : Val} (h : Has n c m v Tword8) :
    ∃ w, v = .lit (.word8 w) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tword8) => show ∃ w, v = .lit (.word8 w) by
    cases canonical (X := expressions) h ok (by simp only [Tword8,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem word64Canonical (ok : ctOK c) {v : Val} (h : Has n c m v Tword64) :
    ∃ w, v = .lit (.word64 w) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tword64) => show ∃ w, v = .lit (.word64 w) by
    cases canonical (X := expressions) h ok (by simp only [Tword64,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem float64Canonical (ok : ctOK c) {v : Val} (h : Has n c m v Tdouble) :
    ∃ w, v = .lit (.float64 w) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tdouble) => show ∃ w, v = .lit (.float64 w) by
    cases canonical (X := expressions) h ok (by simp only [Tdouble,Primitive]; decide)
    exact ⟨_,rfl⟩) v h

theorem refLocCanonical (ok : ctOK c) {v : Val} (h : Has n c m v (Tref t)) :
    ∃ k, v = .loc True k ∧ flookup m k = some (.ref t) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v (Tref t)) =>
    show ∃ k, v = .loc True k ∧ flookup m k = some (.ref t) by
      cases canonical (X := expressions) h ok (by simp only [Tref,Primitive]; decide)
      case ref k hk => exact ⟨k,rfl,hk⟩) v h

theorem bytesLocCanonical (ok : ctOK c) {v : Val} (h : Has n c m v Tword8array) :
    ∃ k, v = .loc True k ∧ flookup m k = some .bytes :=
  (fun (v : Value expressions.Expr) (h : Has n c m v Tword8array) =>
    show ∃ k, v = .loc True k ∧ flookup m k = some .bytes by
      cases canonical (X := expressions) h ok (by simp only [Tword8array,Primitive]; decide)
      case bytes k hk => exact ⟨k,rfl,hk⟩) v h

theorem arrayLocCanonical (ok : ctOK c) {v : Val} (h : Has n c m v (Tarray t)) :
    ∃ k, v = .loc True k ∧ flookup m k = some (.array t) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v (Tarray t)) =>
    show ∃ k, v = .loc True k ∧ flookup m k = some (.array t) by
      cases canonical (X := expressions) h ok (by simp only [Tarray,Primitive]; decide)
      case array k hk => exact ⟨k,rfl,hk⟩) v h

theorem fnCanonical (ok : ctOK c) {a b : Ty} {v : Val} (h : Has n c m v (Tfn a b)) :
    (∃ env x body, v = .closure env x body) ∨ (∃ env fs x, v = .recclosure env fs x) :=
  (fun (v : Value expressions.Expr) (h : Has n c m v (Tfn a b)) =>
    show (∃ env x body, v = .closure env x body) ∨ (∃ env fs x, v = .recclosure env fs x) by
      cases canonical (X := expressions) h ok (by simp only [Tfn,Primitive]; decide) with
      | closure => exact .inl ⟨_,_,_,rfl⟩
      | recclosure => exact .inr ⟨_,_,_,rfl⟩) v h

theorem vectorCanonical (ok : ctOK c) {v : Val} (h : Has n c m v (Tvector t)) :
    ∃ vs : List Val, v = .vector vs ∧ ∀ w ∈ vs, Has n c m w t :=
  (fun (v : Value expressions.Expr) (h : Has n c m v (Tvector t)) =>
    show ∃ vs : List (Value expressions.Expr), v = .vector vs ∧ ∀ w ∈ vs, Has n c m w t by
      cases canonical (X := expressions) h ok (by simp only [Tvector,Primitive]; decide)
      case vector vs hv => exact ⟨vs,rfl,hv⟩) v h

theorem arrayCanonical (ok : ctOK c) (hs : StoreOK c s m) {v : Val}
    (h : Has n c m v (Tarray t)) :
    ∃ k vs, v = .loc True k ∧ flookup m k = some (.array t) ∧
      CakeML.lookup k s = some (.array vs) ∧ ∀ w ∈ vs, Has 0 c m w t := by
  obtain ⟨k,rfl,hk⟩ := arrayLocCanonical ok h
  obtain ⟨cell,found,typed⟩ := readTyped hs hk
  cases cell with
  | array vs => exact ⟨k,vs,rfl,hk,found,typed⟩
  | _ => exact False.elim typed

theorem bytesCanonical (ok : ctOK c) (hs : StoreOK c s m) {v : Val}
    (h : Has n c m v Tword8array) :
    ∃ k ws, v = .loc True k ∧ flookup m k = some .bytes ∧ CakeML.lookup k s = some (.bytes ws) := by
  obtain ⟨k,rfl,hk⟩ := bytesLocCanonical ok h
  obtain ⟨cell,found,typed⟩ := readTyped hs hk
  cases cell with
  | bytes ws => exact ⟨k,ws,rfl,hk,found⟩
  | _ => exact False.elim typed

theorem unitCanonical (ok : ctOK c) {v : Val} (h : Has n c m v (Ttup [])) :
    v = .con none [] := by
  obtain ⟨vs,rfl,rel⟩ := tupleCanonical ok h
  cases vs with
  | nil => rfl
  | cons => exact rel.elim

theorem charListCanonical (ok : ctOK c) (lists : hasLists c) (v : Val) (h : Has n c m v (Tlist Tchar)) :
    ∃ cs, toCharList v = some cs := by
  have ⟨nilOK,consOK,others⟩ := lists
  obtain ⟨tag,vs,ns,fs,same,entry,family,rel⟩ := conCanonical ok nilOK h
  change v = .con (some tag) vs at same
  cases tag <;> simp only [sameType] at family
  subst family
  rename_i x p
  by_cases y : (x,p) = (lit "::",1)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
    obtain ⟨rfl,rfl⟩ : ns = [lit "'a"] ∧ fs = [.var (lit "'a"),Tlist (.var (lit "'a"))] := by
      simpa using entry.symm.trans consOK
    erw [listFields] at rel
    obtain _ | ⟨head,_ | ⟨tail,_ | _⟩⟩ := vs <;> simp only [listRel,and_false] at rel
    have smaller : sizeOf tail < sizeOf v := by rw [same]; simp; omega
    obtain ⟨ch,rfl⟩ := charCanonical ok rel.1
    obtain ⟨cs,hcs⟩ := charListCanonical ok lists tail rel.2.1
    exact ⟨ch::cs,by rw [same]; simp [toCharList,hcs]⟩
  by_cases z : (x,p) = (lit "[]",0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    obtain ⟨rfl,rfl⟩ : ns = [lit "'a"] ∧ fs = [] := by simpa using entry.symm.trans nilOK
    cases vs with
    | nil => exact ⟨[],by rw [same]; simp [toCharList]⟩
    | cons => exact rel.elim
  exact absurd (entry.symm.trans (others x p ⟨y,z⟩)) nofun
termination_by sizeOf v

theorem vsToStringCanonical (ok : ctOK c) :
    ∀ {vs : List Val}, (∀ v ∈ vs, Has n c m v Tstring) → ∃ s, vsToString vs = some s
  | [], _ => ⟨lit "",rfl⟩
  | v::vs, h => by
    have ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    obtain ⟨str,rfl⟩ := strCanonical ok hv
    obtain ⟨rest,hr⟩ := vsToStringCanonical ok hvs
    exact ⟨strcat str rest,by simp [vsToString,hr]⟩

theorem copyArrayMem {src : List A} {off len : Int} {dst : Option (List A × Int)} {res : List A}
    (h : copyArray (src,off) len dst = some res) :
    ∀ x ∈ res, x ∈ src ∨ ∃ ds dstoff, dst = some (ds,dstoff) ∧ x ∈ ds := by
  unfold copyArray at h
  split at h
  · cases h
  · cases dst with
    | none =>
      cases h
      intro x hx
      exact .inl (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    | some p =>
      obtain ⟨ds,dstoff⟩ := p
      dsimp only at h
      split at h
      · cases h
      · cases h
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · exact .inr ⟨ds,dstoff,rfl,List.mem_of_mem_take h3⟩
          · exact .inl (List.mem_of_mem_drop (List.mem_of_mem_take h4))
        · exact .inr ⟨ds,dstoff,rfl,List.mem_of_mem_drop h2⟩

theorem allToRel {P : A → Ty → Prop} {u : Ty} :
    ∀ {xs : List A}, (∀ x ∈ xs, P x u) → listRel P xs (List.replicate xs.length u)
  | [], _ => trivial
  | _::_, h =>
    have ⟨hx,hxs⟩ := List.forall_mem_cons.mp h
    ⟨hx,allToRel hxs⟩

/- Two values of the same type never fail polymorphic equality with a type error. -/
theorem checkEqListOf {vs1 vs2 : List Val} {ts : List Ty}
    (step : ∀ v1 ∈ vs1, ∀ v2 t, Has n c m v1 t → Has n c m v2 t → ∃ b, checkEq v1 v2 = some b)
    (h1 : listRel (Has n c m) vs1 ts) (h2 : listRel (Has n c m) vs2 ts) :
    ∃ b, checkEqList vs1 vs2 = some b := by
  induction vs1 generalizing vs2 ts with
  | nil => cases vs2 <;> cases ts <;> first | exact ⟨true,rfl⟩ | simp [listRel] at *
  | cons v1 vs1 ih =>
    cases vs2 with
    | nil => cases ts <;> simp [listRel] at *
    | cons v2 vs2 =>
      cases ts with
      | nil => simp [listRel] at *
      | cons t ts =>
        obtain ⟨b,hb⟩ := step v1 (.head _) v2 t h1.1 h2.1
        rw [checkEqList,hb]
        cases b with
        | false => exact ⟨false,rfl⟩
        | true => exact ih (fun w hw => step w (.tail _ hw)) h1.2 h2.2

private def valSize : Value E → Nat
  | .con _ vs => 1 + vs.foldr (fun v acc => valSize v + acc) 0
  | .vector vs => 1 + vs.foldr (fun v acc => valSize v + acc) 0
  | _ => 1

private theorem valSizeMem {v : Value E} {vs : List (Value E)} (h : v ∈ vs) :
    valSize v ≤ vs.foldr (fun w acc => valSize w + acc) 0 := by
  induction vs with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · simp
    · have := ih mem; simp; omega

private theorem checkEqSoundAux (ok : ctOK c) :
    ∀ k (v1 : Value staticModel.Expr) (v2 : Val) (t : Ty), valSize v1 < k →
      Has n c m v1 t → Has n c m v2 t → ∃ b, checkEq (v1 : Val) v2 = some b
  | 0, _, _, _, hlt, _, _ => by omega
  | k+1, v1, v2, t, hlt, hv1, hv2 => by
    cases unroll hv1 with
    | int => obtain ⟨_,rfl⟩ := intCanonical ok hv2; exact ⟨_,rfl⟩
    | char => obtain ⟨_,rfl⟩ := charCanonical ok hv2; exact ⟨_,rfl⟩
    | str => obtain ⟨_,rfl⟩ := strCanonical ok hv2; exact ⟨_,rfl⟩
    | word8 => obtain ⟨_,rfl⟩ := word8Canonical ok hv2; exact ⟨_,rfl⟩
    | word64 => obtain ⟨_,rfl⟩ := word64Canonical ok hv2; exact ⟨_,rfl⟩
    | float64 => obtain ⟨_,rfl⟩ := float64Canonical ok hv2; exact ⟨_,rfl⟩
    | ref =>
      rename_i k1 _
      obtain ⟨k2,rfl,_⟩ := refLocCanonical ok hv2; exact ⟨k1 == k2,by simp [checkEq]⟩
    | bytes =>
      rename_i k1 _
      obtain ⟨k2,rfl,_⟩ := bytesLocCanonical ok hv2; exact ⟨k1 == k2,by simp [checkEq]⟩
    | array =>
      rename_i k1 _
      obtain ⟨k2,rfl,_⟩ := arrayLocCanonical ok hv2; exact ⟨k1 == k2,by simp [checkEq]⟩
    | closure =>
      rcases fnCanonical ok hv2 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨true,rfl⟩
    | recclosure hr =>
      obtain ⟨a,b,e,_⟩ := Functions.shape (X := expressions) hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1
      subst e
      rcases fnCanonical ok hv2 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨true,rfl⟩
    | con hc =>
      rename_i vs1 ns1 args fs1 tag1 i
      obtain ⟨tag2,vs2,ns2,fs2,rfl,entry2,same,rel2⟩ := conCanonical ok hc.2.2.2 hv2
      have step : ∀ (xs : List Val), valSize (Value.con (some tag1) xs) < k + 1 →
          listRel (Has n c m) xs (specialize ns1 args fs1) →
          ∃ b, checkEq (.con (some tag1) xs) (.con (some tag2) vs2) = some b := fun xs hlt' r1 => by
        dsimp only [checkEq]
        by_cases h : some tag1 = some tag2 ∧ xs.length = vs2.length
        · rw [ite_eq_left h]
          obtain ⟨eqTag,_⟩ := h
          cases Option.some.inj eqTag
          obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj (hc.2.2.2.symm.trans entry2))
          obtain ⟨rfl,_⟩ := Prod.mk.inj e
          refine checkEqListOf (fun w hw => ?_) r1 rel2
          have smaller : valSize w < k := by
            have := valSizeMem hw; simp only [valSize] at hlt'; omega
          exact fun v2 t => checkEqSoundAux ok k w v2 t smaller
        · rw [ite_eq_right h]
          have cst : ctorSameType (some tag1) (some tag2) := same
          exact ⟨false,by simp [cst]⟩
      exact step vs1 hlt hc.2.2.1
    | tuple rel1 =>
      rename_i vs1 ts
      obtain ⟨vs2,rfl,rel2⟩ := tupleCanonical ok hv2
      have step : ∀ (xs : List Val), valSize (Value.con none xs) < k + 1 →
          listRel (Has n c m) xs ts →
          ∃ b, checkEq (.con none xs) (.con none vs2) = some b := fun xs hlt' r1 => by
        have len : xs.length = vs2.length := (relLength r1).trans (relLength rel2).symm
        dsimp only [checkEq]
        rw [ite_eq_left ⟨rfl,len⟩]
        refine checkEqListOf (fun w hw => ?_) r1 rel2
        have smaller : valSize w < k := by
          have := valSizeMem hw; simp only [valSize] at hlt'; omega
        exact fun v2 t => checkEqSoundAux ok k w v2 t smaller
      exact step vs1 hlt rel1
    | vector hv =>
      rename_i u vs1
      obtain ⟨vs2,rfl,hvs2⟩ := vectorCanonical ok hv2
      have step : ∀ (xs : List Val), valSize (Value.vector xs) < k + 1 →
          (∀ w ∈ xs, Has n c m w u) →
          ∃ b, checkEq (.vector xs) (.vector vs2) = some b := fun xs hlt' r1 => by
        dsimp only [checkEq]
        by_cases len : xs.length = vs2.length
        · rw [ite_eq_left len]
          have h1 := allToRel r1
          have h2 := allToRel hvs2
          rw [← len] at h2
          refine checkEqListOf (fun w hw => ?_) h1 h2
          have smaller : valSize w < k := by
            have := valSizeMem hw; simp only [valSize] at hlt'; omega
          exact fun v2 t => checkEqSoundAux ok k w v2 t smaller
        · rw [ite_eq_right len]
          exact ⟨false,rfl⟩
      exact step vs1 hlt hv.2

theorem checkEqSound (ok : ctOK c) (v1 v2 : Val) (t : Ty)
    (hv1 : Has n c m v1 t) (hv2 : Has n c m v2 t) : ∃ b, checkEq v1 v2 = some b :=
  checkEqSoundAux ok (valSize v1 + 1) v1 v2 t (Nat.lt_succ_self _) hv1 hv2

theorem memSet {xs : List A} {k : Nat} {x y : A} (h : y ∈ xs.set k x) : y = x ∨ y ∈ xs := by
  induction xs generalizing k with
  | nil => cases h
  | cons a as ih =>
    cases k with
    | zero =>
      rcases List.mem_cons.mp h with rfl | mem
      · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem a mem)
    | succ k =>
      rcases List.mem_cons.mp h with rfl | mem
      · exact .inr List.mem_cons_self
      · exact (ih mem).imp_right (List.mem_cons_of_mem a)

/-- Results of an operator on primitive values: an exception or a value. -/
def sumTyped (c : Ctors) (m : StoreTypes) (t : Ty) : Val ⊕ Val → Prop
  | .inl x => Has 0 c m x Texn
  | .inr v => Has 0 c m v t

theorem divException (ok : good c) : Has n c m divExn Texn :=
  by refine roll (.con ⟨nofun,?_,?_,ok.2.2.1.2.2.1⟩) <;> trivial

theorem chrException (ok : good c) : Has n c m chrExn Texn :=
  by refine roll (.con ⟨nofun,?_,?_,ok.2.2.1.2.1⟩) <;> trivial

theorem boolTyped (ok : good c) (p : Prop) [Decidable p] : Has n c m (if p then yes else no) Tbool := by
  have := boolValTyped (n := n) (m := m) ok (decide p)
  by_cases h : p <;> simpa [h] using this

theorem wordArithSome {ι} [Nonempty ι] {o : Arith} {size k} (h : arity? o (.word size) = some k) :
    k = 2 ∧ ∀ a b : Words.Word ι, ∃ w, wordArith o a b = some w := by
  cases o <;> simp [arity?] at h <;> exact ⟨h.symm,fun _ _ => ⟨_,rfl⟩⟩

theorem intArithSome {o : Arith} {k} (h : arity? o .int = some k) :
    k = 2 ∧ ∀ a b, ∃ r, intArith o a b = some r := by
  cases o <;> simp [arity?] at h
  case div r | mod r => cases r <;> exact ⟨h.symm,fun _ _ => ⟨_,rfl⟩⟩
  all_goals exact ⟨h.symm,fun _ _ => ⟨_,rfl⟩⟩

theorem floatArithSome {o : Arith} {ws : List Word64} (h : arity? o .float64 = some ws.length) :
    ∃ w, floatArith o ws = some w := by
  cases o <;> simp [arity?] at h <;>
    (rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | _⟩⟩⟩ <;> simp at h) <;> exact ⟨_,rfl⟩

theorem arithSound (ok : good c) {o : Arith} {p : Prim} {vs : List Val} (h : arity? o p = some vs.length) :
    ∃ r, doArith o p vs = some r ∧ sumTyped c m (primType p) r := by
  cases p with
  | int =>
    obtain ⟨two,run⟩ := intArithSome h
    rcases vs with _ | ⟨a,_ | ⟨b,_ | _⟩⟩ <;> simp at two
    obtain ⟨r,hr⟩ := run (theInt a) (theInt b)
    cases r with
    | none => exact ⟨.inl divExn,by simp only [doArith,hr]; rfl,divException ok⟩
    | some i => exact ⟨.inr (.lit (.int i)),by simp only [doArith,hr]; rfl,roll .int⟩
  | word size =>
    cases size
    · obtain ⟨two,run⟩ := wordArithSome (ι := Twice (Twice (Twice Unit))) h
      rcases vs with _ | ⟨a,_ | ⟨b,_ | _⟩⟩ <;> simp at two
      obtain ⟨w,hw⟩ := run (theWord8 a) (theWord8 b)
      exact ⟨.inr (.lit (.word8 w)),by simp only [doArith,hw]; rfl,roll .word8⟩
    · obtain ⟨two,run⟩ := wordArithSome (ι := Twice (Twice (Twice (Twice (Twice (Twice Unit)))))) h
      rcases vs with _ | ⟨a,_ | ⟨b,_ | _⟩⟩ <;> simp at two
      obtain ⟨w,hw⟩ := run (theWord64 a) (theWord64 b)
      exact ⟨.inr (.lit (.word64 w)),by simp only [doArith,hw]; rfl,roll .word64⟩
  | float64 =>
    obtain ⟨w,hw⟩ := floatArithSome (ws := vs.map theFloat) (by simpa using h)
    exact ⟨.inr (.lit (.float64 w)),by simp only [doArith,hw]; rfl,roll .float64⟩
  | bool =>
    cases o <;> simp [arity?] at h
    rcases vs with _ | ⟨a,_ | _⟩ <;> simp at h
    by_cases e : asBool a = some true
    · exact ⟨.inr no,by simp [doArith,e],boolValTyped ok false⟩
    · exact ⟨.inr yes,by simp [doArith,e],boolValTyped ok true⟩
  | char | str => cases o <;> simp [arity?] at h

theorem convertSound (ok : good c) {p q : Prim} (h : convertible p q) (v : Val) :
    ∃ r, doConvert v p q = some r ∧ sumTyped c m (primType q) r := by
  cases p <;> (try cases ‹WordSize›) <;> cases q <;> (try cases ‹WordSize›) <;>
    first | exact h.elim | exact ⟨_,rfl,roll .int⟩ | exact ⟨_,rfl,roll .char⟩ | exact ⟨_,rfl,roll .word8⟩ |
      exact ⟨_,rfl,roll .word64⟩ | exact ⟨_,rfl,roll .float64⟩ | skip
  by_cases out : theInt v < 0 ∨ theInt v > 255
  · exact ⟨.inl chrExn,by simp only [doConvert,ite_eq_left out],chrException ok⟩
  · exact ⟨.inr (.lit (.char _)),by simp only [doConvert,ite_eq_right out]; rfl,roll .char⟩

theorem testSound (ok : good c) {o : Test} {p : Prim} {v w : Val} (h : testable o p)
    (hv : Has 0 c m v (primType p)) (hw : Has 0 c m w (primType p)) : ∃ b, checkTest o p v w = some b := by
  cases o with
  | equal =>
    have both : checkPrim p v ∧ checkPrim p w := ⟨primSound ok.1 ok.2.1 p hv,primSound ok.1 ok.2.1 p hw⟩
    rw [checkTest,ite_eq_left both]
    split
    · exact ⟨_,rfl⟩
    · exact checkEqSound ok.1 v w _ hv hw
  | compare o =>
    cases p with
    | int => obtain ⟨_,rfl⟩ := intCanonical ok.1 hv; obtain ⟨_,rfl⟩ := intCanonical ok.1 hw; exact ⟨_,rfl⟩
    | char => obtain ⟨_,rfl⟩ := charCanonical ok.1 hv; obtain ⟨_,rfl⟩ := charCanonical ok.1 hw; exact ⟨_,rfl⟩
    | str => obtain ⟨_,rfl⟩ := strCanonical ok.1 hv; obtain ⟨_,rfl⟩ := strCanonical ok.1 hw; exact ⟨_,rfl⟩
    | float64 => obtain ⟨_,rfl⟩ := float64Canonical ok.1 hv; obtain ⟨_,rfl⟩ := float64Canonical ok.1 hw; exact ⟨_,rfl⟩
    | word size =>
      cases size
      · obtain ⟨_,rfl⟩ := word8Canonical ok.1 hv; obtain ⟨_,rfl⟩ := word8Canonical ok.1 hw; exact ⟨_,rfl⟩
      · exact h.elim
    | bool => exact h.elim
  | altCompare o =>
    obtain rfl : p = .str := h
    obtain ⟨_,rfl⟩ := strCanonical ok.1 hv; obtain ⟨_,rfl⟩ := strCanonical ok.1 hw; exact ⟨_,rfl⟩

/- Two values of the same type are always comparable. -/
theorem compareValsOf {vs1 vs2 : List Val} {ts : List Ty}
    (step : ∀ v1 ∈ vs1, ∀ v2 t, Has n c m v1 t → Has n c m v2 t → ∃ i, compareVal v1 v2 = .val i)
    (h1 : listRel (Has n c m) vs1 ts) (h2 : listRel (Has n c m) vs2 ts) :
    ∃ i, compareVals vs1 vs2 = .val i := by
  induction vs1 generalizing vs2 ts with
  | nil => cases vs2 <;> cases ts <;> first | exact ⟨0,rfl⟩ | simp [listRel] at *
  | cons v1 vs1 ih =>
    cases vs2 with
    | nil => cases ts <;> simp [listRel] at *
    | cons v2 vs2 =>
      cases ts with
      | nil => simp [listRel] at *
      | cons t ts =>
        obtain ⟨i,hi⟩ := step v1 (.head _) v2 t h1.1 h2.1
        rw [compareVals,hi]
        by_cases z : i = 0
        · simpa [z] using ih (fun w hw => step w (.tail _ hw)) h1.2 h2.2
        · exact ⟨i,by simp [z]⟩

theorem compareStampSame : ∀ {a b : Stamp}, sameType a b → ∃ i, compareStamp (some a) (some b) = .val i
  | .typeStamp .., .typeStamp .., h => ⟨_,ite_eq_right (not_not_intro h)⟩
  | .exnStamp _, .exnStamp _, _ => ⟨_,rfl⟩

private theorem compareSoundAux (ok : ctOK c) :
    ∀ k (v1 : Value staticModel.Expr) (v2 : Val) (t : Ty), valSize v1 < k →
      Has n c m v1 t → Has n c m v2 t → ∃ i, compareVal (v1 : Val) v2 = .val i
  | 0, _, _, _, hlt, _, _ => by omega
  | k+1, v1, v2, t, hlt, hv1, hv2 => by
    cases unroll hv1 with
    | int => obtain ⟨_,rfl⟩ := intCanonical ok hv2; exact ⟨_,rfl⟩
    | char => obtain ⟨_,rfl⟩ := charCanonical ok hv2; exact ⟨_,rfl⟩
    | str => obtain ⟨_,rfl⟩ := strCanonical ok hv2; exact ⟨_,rfl⟩
    | word8 => obtain ⟨_,rfl⟩ := word8Canonical ok hv2; exact ⟨_,rfl⟩
    | word64 => obtain ⟨_,rfl⟩ := word64Canonical ok hv2; exact ⟨_,rfl⟩
    | float64 => obtain ⟨_,rfl⟩ := float64Canonical ok hv2; exact ⟨_,rfl⟩
    | ref => obtain ⟨_,rfl,_⟩ := refLocCanonical ok hv2; exact ⟨_,by simp [compareVal]; rfl⟩
    | bytes => obtain ⟨_,rfl,_⟩ := bytesLocCanonical ok hv2; exact ⟨_,by simp [compareVal]; rfl⟩
    | array => obtain ⟨_,rfl,_⟩ := arrayLocCanonical ok hv2; exact ⟨_,by simp [compareVal]; rfl⟩
    | closure =>
      rcases fnCanonical ok hv2 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨0,rfl⟩
    | recclosure hr =>
      obtain ⟨a,b,e,_⟩ := Functions.shape (X := expressions) hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1
      subst e
      rcases fnCanonical ok hv2 with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨0,rfl⟩
    | con hc =>
      rename_i vs1 ns1 args fs1 tag1 i
      obtain ⟨tag2,vs2,ns2,fs2,rfl,entry2,same,rel2⟩ := conCanonical ok hc.2.2.2 hv2
      have step : ∀ (xs : List Val), valSize (Value.con (some tag1) xs) < k + 1 →
          listRel (Has n c m) xs (specialize ns1 args fs1) →
          ∃ i, compareVal (.con (some tag1) xs) (.con (some tag2) vs2) = .val i := fun xs hlt' r1 => by
        have cst : ctorSameType (some tag1) (some tag2) := same
        dsimp only [compareVal]
        rw [ite_eq_right (not_not_intro cst)]
        split
        · rename_i eqTag
          split
          · cases Option.some.inj eqTag
            obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj (hc.2.2.2.symm.trans entry2))
            obtain ⟨rfl,_⟩ := Prod.mk.inj e
            refine compareValsOf (fun w hw => ?_) r1 rel2
            have smaller : valSize w < k := by
              have := valSizeMem hw; simp only [valSize] at hlt'; omega
            exact fun v2 t => compareSoundAux ok k w v2 t smaller
          · exact ⟨_,rfl⟩
        · repeat' split
          all_goals first | exact ⟨_,rfl⟩ | exact compareStampSame same
      exact step vs1 hlt hc.2.2.1
    | tuple rel1 =>
      rename_i vs1 ts
      obtain ⟨vs2,rfl,rel2⟩ := tupleCanonical ok hv2
      have step : ∀ (xs : List Val), valSize (Value.con none xs) < k + 1 →
          listRel (Has n c m) xs ts →
          ∃ i, compareVal (.con none xs) (.con none vs2) = .val i := fun xs hlt' r1 => by
        have len : xs.length = vs2.length := (relLength r1).trans (relLength rel2).symm
        dsimp only [compareVal]
        rw [ite_eq_right (not_not_intro (show ctorSameType none none from trivial)),ite_eq_left rfl,ite_eq_left len]
        refine compareValsOf (fun w hw => ?_) r1 rel2
        have smaller : valSize w < k := by
          have := valSizeMem hw; simp only [valSize] at hlt'; omega
        exact fun v2 t => compareSoundAux ok k w v2 t smaller
      exact step vs1 hlt rel1
    | vector hv =>
      rename_i u vs1
      obtain ⟨vs2,rfl,hvs2⟩ := vectorCanonical ok hv2
      have step : ∀ (xs : List Val), valSize (Value.vector xs) < k + 1 →
          (∀ w ∈ xs, Has n c m w u) →
          ∃ i, compareVal (.vector xs) (.vector vs2) = .val i := fun xs hlt' r1 => by
        dsimp only [compareVal]
        split
        · rename_i len
          have h1 := allToRel r1
          have h2 := allToRel hvs2
          rw [← len] at h2
          refine compareValsOf (fun w hw => ?_) h1 h2
          have smaller : valSize w < k := by
            have := valSizeMem hw; simp only [valSize] at hlt'; omega
          exact fun v2 t => compareSoundAux ok k w v2 t smaller
        · exact ⟨_,rfl⟩
      exact step vs1 hlt hv.2

theorem compareSound (ok : ctOK c) (v1 v2 : Val) (t : Ty)
    (hv1 : Has n c m v1 t) (hv2 : Has n c m v2 t) : ∃ i, compareVal v1 v2 = .val i :=
  compareSoundAux ok (valSize v1 + 1) v1 v2 t (Nat.lt_succ_self _) hv1 hv2

theorem relOf {vs : List Val} {ts} (same : ∀ u ∈ ts, u = t) (h : listRel (Has n c m) vs ts) :
    ∀ v ∈ vs, Has n c m v t := by
  induction vs generalizing ts with
  | nil => nofun
  | cons v vs ih =>
    cases ts with
    | nil => exact h.elim
    | cons u ts =>
      have ⟨hu,hts⟩ := List.forall_mem_cons.mp same
      exact List.forall_mem_cons.mpr ⟨hu ▸ h.1,ih hts h.2⟩

/-- Soundness for the operators that leave the foreign state alone. None of them aborts. -/
theorem localSound {op : Op} {ts} {vs : List Val} (ffi : Foreign α) (ok : good c) (hs : StoreOK c s m)
    (notCall : op ≠ .call) (notPtrEq : op ≠ .ptrEq) (notForeign : ∀ x, op ≠ .ffi x)
    (ht : typeOp op ts t) (free : checkFree 0 [] t) (args : listRel (Has 0 c m) vs ts) :
    ∃ f s' r, storeTypeExtension m f ∧ StoreOK c s' f ∧
      doTyped (s,ffi) op vs = some ((s',ffi),r) ∧
      match r with
      | .val v => Has 0 c f v t
      | .err (.raise v) => Has 0 c f v Texn
      | .err (.abort _) => False := by
  have extR := store_type_extension_refl Nat CellType m
  cases op <;> simp only [typeOp] at ht
  case call => exact (notCall rfl).elim
  case ptrEq => exact (notPtrEq rfl).elim
  case ffi x => exact (notForeign x rfl).elim
  case alloc =>
    obtain ⟨f,s',v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs (.inl rfl) ht free args
    exact ⟨f,s',.val v,ext,typed,run,hv⟩
  case read =>
    obtain ⟨f,s',v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs (.inr (.inl rfl)) ht free args
    exact ⟨f,s',.val v,ext,typed,run,hv⟩
  case write =>
    obtain ⟨f,s',v,ext,typed,run,hv⟩ := primitive ffi ok.1 hs (.inr (.inr rfl)) ht free args
    exact ⟨f,s',.val v,ext,typed,run,hv⟩
  case listAppend =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨xs,hx,hxs⟩ := listCanonical ok.1 ok.2.2.2 v1 args.1
    obtain ⟨ys,hy,hys⟩ := listCanonical ok.1 ok.2.2.2 v2 args.2
    have fa : checkFree 0 [] a := by simpa [Tlist,checkFree] using free
    refine ⟨m,s,.val (listToV (xs ++ ys)),extR,hs,by simp only [doTyped,hx,hy]; rfl,?_⟩
    exact listToVTyped ok fa fun w hw => (List.mem_append.mp hw).elim (hxs w) (hys w)
  case equality =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨b,hb⟩ := checkEqSound ok.1 v1 v2 a args.1 args.2
    have hb' : checkEq v1 v2 = some b := hb
    exact ⟨m,s,.val (if b then yes else no),extR,hs,by simp only [doTyped,hb']; rfl,boolValTyped ok b⟩
  case configGC =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨j,rfl⟩ := intCanonical ok.1 args.2
    exact ⟨m,s,.val (.con none []),extR,hs,rfl,roll (.tuple True.intro)⟩
  case vfromList =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨xs,hx,hxs⟩ := listCanonical ok.1 ok.2.2.2 v args
    have fa : checkFree 0 [] a := by simpa [Tvector,checkFree] using free
    exact ⟨m,s,.val (.vector xs),extR,hs,by simp only [doTyped,hx]; rfl,roll (.vector ⟨fa,hxs⟩)⟩
  case vsub =>
    subst ts
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨xs,rfl,hxs⟩ := vectorCanonical ok.1 args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases lt : i.natAbs < xs.length
      · exact ⟨m,s,.val xs[i.natAbs],extR,hs,by simp only [doTyped,ite_eq_right neg,dite_eq_left lt]; rfl,hxs _ (List.getElem_mem lt)⟩
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_right neg,dite_eq_right lt]; rfl,subException ok⟩
  case vlength =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨xs,rfl,_⟩ := vectorCanonical ok.1 args
    exact ⟨m,s,.val (.lit (.int (Int.ofNat xs.length))),extR,hs,rfl,roll .int⟩
  case copyVecVec =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨xs,rfl,hxs⟩ := vectorCanonical ok.1 args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2
    have fa : checkFree 0 [] a := by simpa [Tvector,checkFree] using free
    cases h : copyArray (xs,off) len none with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,h]; rfl,subException ok⟩
    | some cs =>
      refine ⟨m,s,.val (.vector cs),extR,hs,by simp only [doTyped,h]; rfl,roll (.vector ⟨fa,fun x hx => ?_⟩)⟩
      rcases copyArrayMem h x hx with m1 | ⟨_,_,hc,_⟩
      · exact hxs x m1
      · cases hc
  case aalloc =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,rfl⟩ := intCanonical ok.1 args.1
    by_cases neg : k < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_left neg]; rfl,subException ok⟩
    · have fa : checkFree 0 [] a := by simpa [Tarray,checkFree] using free
      have elems : ∀ x ∈ List.replicate k.natAbs v2, Has 0 c m x a := fun x hx =>
        (List.eq_of_mem_replicate hx) ▸ args.2
      obtain ⟨s',f,lnum,ext,ha,typed,hk⟩ :=
        store_alloc_type_sound staticModel c m s (.array (List.replicate k.natAbs v2)) (.array a)
          ⟨ok.1,hs,elems⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      exact ⟨f,_,.val (.loc True s.length),ext,typed,by simp only [doTyped,ite_eq_right neg]; rfl,roll (.array ⟨fa,hk⟩)⟩
  case aallocEmpty =>
    obtain ⟨rfl,a,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    have eq := unitCanonical ok.1 args
    subst eq
    have fa : checkFree 0 [] a := by simpa [Tarray,checkFree] using free
    obtain ⟨s',f,lnum,ext,ha,typed,hk⟩ :=
      store_alloc_type_sound staticModel c m s (.array []) (.array a) ⟨ok.1,hs,nofun⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    exact ⟨f,_,.val (.loc True s.length),ext,typed,rfl,roll (.array ⟨fa,hk⟩)⟩
  case asub =>
    subst ts
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,xs,rfl,_,found,hxs⟩ := arrayCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases lt : i.natAbs < xs.length
      · exact ⟨m,s,.val xs[i.natAbs],extR,hs,by simp only [doTyped,found,ite_eq_right neg,dite_eq_left lt]; rfl,hxs _ (List.getElem_mem lt)⟩
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right neg,dite_eq_right lt]; rfl,subException ok⟩
  case alength =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨k,xs,rfl,_,found,_⟩ := arrayCanonical ok.1 hs args
    exact ⟨m,s,.val (.lit (.int (Int.ofNat xs.length))),extR,hs,by simp only [doTyped,found]; rfl,roll .int⟩
  case aupdate =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,xs,rfl,hk,found,hxs⟩ := arrayCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2.1
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases ge : i.natAbs ≥ xs.length
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right neg,ite_eq_left ge]; rfl,subException ok⟩
      · have elems : ∀ y ∈ lupdate v3 i.natAbs xs, Has 0 c m y a := fun y hy =>
          (memSet hy).elim (fun e => e ▸ args.2.2) (hxs y)
        obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s
          (.array (lupdate v3 i.natAbs xs)) (.array a) k ⟨hs,hk,elems⟩
        refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
        simp only [doTyped,found,ite_eq_right neg,ite_eq_right ge]
        erw [writeArrayEq,ha]
        rfl
  case copyVecArr =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | ⟨v5,_ | _⟩⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨xs,rfl,hxs⟩ := vectorCanonical ok.1 args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2.1
    obtain ⟨dst,ws,rfl,hk,found,hws⟩ := arrayCanonical ok.1 hs args.2.2.2.1
    obtain ⟨dstoff,rfl⟩ := intCanonical ok.1 args.2.2.2.2
    cases h : copyArray (xs,off) len (some (ws,dstoff)) with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,h]; rfl,subException ok⟩
    | some cs =>
      have elems : ∀ x ∈ cs, Has 0 c m x a := fun x hx => by
        rcases copyArrayMem h x hx with m1 | ⟨_,_,hc,m2⟩
        · exact hxs x m1
        · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hc)
          exact hws x m2
      obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.array cs) (.array a) dst ⟨hs,hk,elems⟩
      refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,found,h]
      erw [writeArrayEq,ha]
      rfl
  case copyArrVec =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨src,ws,rfl,_,found,hws⟩ := arrayCanonical ok.1 hs args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2
    have fa : checkFree 0 [] a := by simpa [Tvector,checkFree] using free
    cases h : copyArray (ws,off) len none with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,h]; rfl,subException ok⟩
    | some cs =>
      refine ⟨m,s,.val (.vector cs),extR,hs,by simp only [doTyped,found,h]; rfl,roll (.vector ⟨fa,fun x hx => ?_⟩)⟩
      rcases copyArrayMem h x hx with m1 | ⟨_,_,hc,_⟩
      · exact hws x m1
      · cases hc
  case copyArrArr =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | ⟨v5,_ | _⟩⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨src,ws,rfl,_,fsrc,hws⟩ := arrayCanonical ok.1 hs args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2.1
    obtain ⟨dst,ds,rfl,hk,fdst,hds⟩ := arrayCanonical ok.1 hs args.2.2.2.1
    obtain ⟨dstoff,rfl⟩ := intCanonical ok.1 args.2.2.2.2
    cases h : copyArray (ws,off) len (some (ds,dstoff)) with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,fsrc,fdst,h]; rfl,subException ok⟩
    | some cs =>
      have elems : ∀ x ∈ cs, Has 0 c m x a := fun x hx => by
        rcases copyArrayMem h x hx with m1 | ⟨_,_,hc,m2⟩
        · exact hws x m1
        · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj hc)
          exact hds x m2
      obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.array cs) (.array a) dst ⟨hs,hk,elems⟩
      refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,fsrc,fdst,h]
      erw [writeArrayEq,ha]
      rfl
  case implode =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨cs,hcs⟩ := charListCanonical ok.1 ok.2.2.2 v args
    exact ⟨m,s,.val (.lit (.str (.implode cs))),extR,hs,by simp only [doTyped,hcs]; rfl,roll .str⟩
  case explode =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args
    refine ⟨m,s,.val (listToV (str.bytes.map fun ch => .lit (.char ch))),extR,hs,rfl,?_⟩
    refine listToVTyped ok (by simp [Tchar,checkFree]) fun w hw => ?_
    obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hw
    exact roll .char
  case strsub =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases lt : i.natAbs < str.bytes.length
      · exact ⟨m,s,.val (.lit (.char str.bytes[i.natAbs])),extR,hs,by simp only [doTyped,ite_eq_right neg,dite_eq_left lt]; rfl,roll .char⟩
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_right neg,dite_eq_right lt]; rfl,subException ok⟩
  case strlen =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args
    exact ⟨m,s,.val (.lit (.int (Int.ofNat (strlen str)))),extR,hs,rfl,roll .int⟩
  case strcat =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨xs,hx,hxs⟩ := listCanonical ok.1 ok.2.2.2 v args
    obtain ⟨str,hstr⟩ := vsToStringCanonical ok.1 hxs
    exact ⟨m,s,.val (.lit (.str str)),extR,hs,by simp only [doTyped,hx,hstr]; rfl,roll .str⟩
  case copyStrStr =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2
    cases h : copyArray (str.bytes,off) len none with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,h]; rfl,subException ok⟩
    | some cs => exact ⟨m,s,.val (.lit (.str (.implode cs))),extR,hs,by simp only [doTyped,h]; rfl,roll .str⟩
  case strScanEq =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | _⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨start,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨stop,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨ch,rfl⟩ := charCanonical ok.1 args.2.2.1
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args.2.2.2
    by_cases h : 0 ≤ start ∧ start ≤ Int.ofNat (strlen str) ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat (strlen str)
    · exact ⟨m,s,.val (.lit (.int (Int.ofNat (scanEq start.natAbs stop.natAbs ch str)))),extR,hs,
        by simp only [doTyped,ite_eq_left h]; rfl,roll .int⟩
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_right h]; rfl,subException ok⟩
  case strScanNeq =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | _⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨start,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨stop,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨ch,rfl⟩ := charCanonical ok.1 args.2.2.1
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args.2.2.2
    by_cases h : 0 ≤ start ∧ start ≤ Int.ofNat (strlen str) ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat (strlen str)
    · exact ⟨m,s,.val (.lit (.int (Int.ofNat (scanNeq start.natAbs stop.natAbs ch str)))),extR,hs,
        by simp only [doTyped,ite_eq_left h]; rfl,roll .int⟩
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_right h]; rfl,subException ok⟩
  case aw8alloc =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨w,rfl⟩ := word8Canonical ok.1 args.2
    by_cases neg : k < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,ite_eq_left neg]; rfl,subException ok⟩
    · obtain ⟨s',f,lnum,ext,ha,typed,hk⟩ :=
        store_alloc_type_sound staticModel c m s (.bytes (List.replicate k.natAbs w)) .bytes ⟨ok.1,hs,trivial⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      exact ⟨f,_,.val (.loc True s.length),ext,typed,by simp only [doTyped,ite_eq_right neg]; rfl,roll (.bytes hk)⟩
  case aw8sub =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases lt : i.natAbs < ws.length
      · exact ⟨m,s,.val (.lit (.word8 ws[i.natAbs])),extR,hs,by simp only [doTyped,found,ite_eq_right neg,dite_eq_left lt]; rfl,roll .word8⟩
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right neg,dite_eq_right lt]; rfl,subException ok⟩
  case aw8length =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    obtain ⟨k,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args
    exact ⟨m,s,.val (.lit (.int (Int.ofNat ws.length))),extR,hs,by simp only [doTyped,found]; rfl,roll .int⟩
  case aw8update =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,ws,rfl,hk,found⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨w,rfl⟩ := word8Canonical ok.1 args.2.2
    by_cases neg : i < 0
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_left neg]; rfl,subException ok⟩
    · by_cases ge : i.natAbs ≥ ws.length
      · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right neg,ite_eq_left ge]; rfl,subException ok⟩
      · obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s
          (.bytes (lupdate w i.natAbs ws)) .bytes k ⟨hs,hk,trivial⟩
        refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
        simp only [doTyped,found,ite_eq_right neg,ite_eq_right ge]
        erw [writeBytesEq,ha]
        rfl
  case copyAw8Aw8 =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | ⟨v5,_ | _⟩⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨src,ws,rfl,_,fsrc⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2.1
    obtain ⟨dst,ds,rfl,hk,fdst⟩ := bytesCanonical ok.1 hs args.2.2.2.1
    obtain ⟨dstoff,rfl⟩ := intCanonical ok.1 args.2.2.2.2
    cases h : copyArray (ws,off) len (some (ds,dstoff)) with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,fsrc,fdst,h]; rfl,subException ok⟩
    | some cs =>
      obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.bytes cs) .bytes dst ⟨hs,hk,trivial⟩
      refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,fsrc,fdst,h]
      erw [writeBytesEq,ha]
      rfl
  case aw8ScanEq =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | _⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨start,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨stop,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨w,rfl⟩ := word8Canonical ok.1 args.2.2.1
    obtain ⟨k,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args.2.2.2
    by_cases h : 0 ≤ start ∧ start ≤ Int.ofNat ws.length ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat ws.length
    · exact ⟨m,s,.val (.lit (.int (Int.ofNat _))),extR,hs,by simp only [doTyped,found,ite_eq_left h]; rfl,roll .int⟩
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right h]; rfl,subException ok⟩
  case aw8ScanNeq =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | _⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨start,rfl⟩ := intCanonical ok.1 args.1
    obtain ⟨stop,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨w,rfl⟩ := word8Canonical ok.1 args.2.2.1
    obtain ⟨k,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args.2.2.2
    by_cases h : 0 ≤ start ∧ start ≤ Int.ofNat ws.length ∧ 0 ≤ stop ∧ stop ≤ Int.ofNat ws.length
    · exact ⟨m,s,.val (.lit (.int (Int.ofNat _))),extR,hs,by simp only [doTyped,found,ite_eq_left h]; rfl,roll .int⟩
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,ite_eq_right h]; rfl,subException ok⟩
  case arith o p =>
    obtain ⟨same,rfl,count⟩ := ht
    rw [← relLength args] at count
    have valid : ∀ v ∈ vs, checkPrim p v := fun v hv => primSound ok.1 ok.2.1 p (relOf same args v hv)
    obtain ⟨r,run,typed⟩ := arithSound (m := m) ok count
    cases r with
    | inl x => exact ⟨m,s,.err (.raise x),extR,hs,by simp only [doTyped,ite_eq_left valid,run]; rfl,typed⟩
    | inr v => exact ⟨m,s,.val v,extR,hs,by simp only [doTyped,ite_eq_left valid,run]; rfl,typed⟩
  case convert p q =>
    obtain ⟨rfl,rfl,conv⟩ := ht
    rcases vs with _ | ⟨v,_ | _⟩ <;> simp [listRel] at args
    have valid : checkPrim p v := primSound ok.1 ok.2.1 p args
    obtain ⟨r,run,typed⟩ := convertSound (m := m) ok conv v
    cases r with
    | inl x => exact ⟨m,s,.err (.raise x),extR,hs,by simp only [doTyped,ite_eq_left valid,run]; rfl,typed⟩
    | inr v => exact ⟨m,s,.val v,extR,hs,by simp only [doTyped,ite_eq_left valid,run]; rfl,typed⟩
  case test o p =>
    obtain ⟨rfl,rfl,able⟩ := ht
    rcases vs with _ | ⟨v,_ | ⟨w,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨b,hb⟩ := testSound ok able args.1 args.2
    exact ⟨m,s,.val (if b then yes else no),extR,hs,by simp only [doTyped,hb]; rfl,boolValTyped ok b⟩
  case polyCompare =>
    obtain ⟨a,rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v,_ | ⟨w,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨i,hi⟩ := compareSound ok.1 v w a args.1 args.2
    exact ⟨m,s,.val (.lit (.int i)),extR,hs,by simp only [doTyped,hi]; rfl,roll .int⟩
  case aw8subBit =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2
    by_cases h : 0 ≤ i ∧ i.natAbs / 8 < ws.length
    · exact ⟨m,s,.val (if _ then yes else no),extR,hs,by simp only [doTyped,found,dite_eq_left h]; rfl,boolTyped ok _⟩
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,dite_eq_right h]; rfl,subException ok⟩
  case aw8updateBit =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨k,ws,rfl,hk,found⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨i,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨b,hb⟩ := boolCanonical ok.1 ok.2.1 args.2.2
    have hb' : asBool v3 = some b := hb
    by_cases h : 0 ≤ i ∧ i.natAbs / 8 < ws.length
    · obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s
        (.bytes (lupdate (Words.setComponent (i.natAbs % 8) (b = true) ws[i.natAbs / 8] : Byte) (i.natAbs / 8) ws))
        .bytes k ⟨hs,hk,trivial⟩
      refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,found,hb',dite_eq_left h]
      erw [writeBytesEq,ha]
      rfl
    · exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,hb',dite_eq_right h]; rfl,subException ok⟩
  case copyStrAw8 =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | ⟨v4,_ | ⟨v5,_ | _⟩⟩⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨str,rfl⟩ := strCanonical ok.1 args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2.1
    obtain ⟨dst,ws,rfl,hk,found⟩ := bytesCanonical ok.1 hs args.2.2.2.1
    obtain ⟨dstoff,rfl⟩ := intCanonical ok.1 args.2.2.2.2
    cases h : copyArray (str.bytes,off) len (some (ws.map Words.wordToChar,dstoff)) with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,h]; rfl,subException ok⟩
    | some cs =>
      obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.bytes (cs.map Words.charToWord)) .bytes dst
        ⟨hs,hk,trivial⟩
      refine ⟨m,s',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,found,h]
      erw [writeBytesEq,ha]
      rfl
  case copyAw8Str =>
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | ⟨v3,_ | _⟩⟩⟩ <;> simp [listRel] at args
    obtain ⟨src,ws,rfl,_,found⟩ := bytesCanonical ok.1 hs args.1
    obtain ⟨off,rfl⟩ := intCanonical ok.1 args.2.1
    obtain ⟨len,rfl⟩ := intCanonical ok.1 args.2.2
    cases h : copyArray (ws,off) len none with
    | none => exact ⟨m,s,.err (.raise subscriptExn),extR,hs,by simp only [doTyped,found,h]; rfl,subException ok⟩
    | some cs =>
      exact ⟨m,s,.val (.lit (.str (.implode (cs.map Words.wordToChar)))),extR,hs,by simp only [doTyped,found,h]; rfl,roll .str⟩

/-- Soundness for every operator with a type in `doApp`. Only a foreign call can change
    the foreign state or abort, and it never aborts with a type error. -/
theorem opSound {op : Op} {ts} {vs : List Val} (ffi : Foreign α) (ok : good c) (hs : StoreOK c s m)
    (notCall : op ≠ .call) (notPtrEq : op ≠ .ptrEq)
    (ht : typeOp op ts t) (free : checkFree 0 [] t) (args : listRel (Has 0 c m) vs ts) :
    ∃ f s' ffi' r, storeTypeExtension m f ∧ StoreOK c s' f ∧
      doApp (s,ffi) op vs = some ((s',ffi'),r) ∧
      match r with
      | .val v => Has 0 c f v t
      | .err (.raise v) => Has 0 c f v Texn
      | .err (.abort (.ffi _)) => True
      | .err (.abort _) => False := by
  rw [typedApp ht]
  by_cases foreign : ∃ x, op = .ffi x
  · obtain ⟨x,rfl⟩ := foreign
    have extR := store_type_extension_refl Nat CellType m
    obtain ⟨rfl,rfl⟩ := ht
    rcases vs with _ | ⟨v1,_ | ⟨v2,_ | _⟩⟩ <;> simp [listRel] at args
    obtain ⟨conf,rfl⟩ := strCanonical ok.1 args.1
    obtain ⟨k,ws,rfl,hk,found⟩ := bytesCanonical ok.1 hs args.2
    cases h : callForeign ffi (.external x) (conf.bytes.map Words.charToWord) ws with
    | final e => exact ⟨m,s,ffi,.err (.abort (.ffi e)),extR,hs,by simp only [doTyped,found,h]; rfl,trivial⟩
    | back ffi' us =>
      obtain ⟨s',ha,typed⟩ := store_assign_type_sound staticModel c m s (.bytes us) .bytes k ⟨hs,hk,trivial⟩
      refine ⟨m,s',ffi',.val (.con none []),extR,typed,?_,roll (.tuple True.intro)⟩
      simp only [doTyped,found,h]
      erw [writeBytesEq,ha]
      rfl
  · obtain ⟨f,s',r,ext,typed,run,hr⟩ :=
      localSound ffi ok hs notCall notPtrEq (fun x e => foreign ⟨x,e⟩) ht free args
    refine ⟨f,s',ffi,r,ext,typed,run,?_⟩
    rcases r with v | v | a
    · exact hr
    · exact hr
    · exact hr.elim

end Hol2Lean.CakeML.Ref
