import Hol2Lean.Candle.Monadic.Proof.Clash

/- Put the remaining results in the form stated by HOL4. -/
namespace Hol2Lean.Candle.Monadic.Proof
open Faithful Standard Lib
open Synth (H_term H_type H_update h_typeof h_updates h_types_of_upd h_consts_of_upd h_equation
  h_INST_CORE h_TYPE_SUBST)

theorem listRelMap {α β} (f : α → β) : ∀ (l : List α) k, listRel (fun x y => x = f y) k l → l.map f = k
  | [], [], _ => rfl
  | _::l, _::_, h => by rw [List.map_cons, listRelMap f l _ h.2, ← h.1]
  | [], _::_, h | _::_, [], h => h.elim

theorem appendDisjoint {α} {l k : List α} (h : (l ++ k).Nodup) : disjoint (listSet l) (listSet k) :=
  fun x a b => (List.nodup_append.mp h).2.2 x a x b rfl

theorem ofSorted : ∀ {l}, Synth.h_hypset_ok l → Ordered l
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | x::y::l, h => by
    have h : cmp x y = .lt ∧ Synth.h_hypset_ok (y::l) := h
    have ih := ofSorted h.2
    exact List.pairwise_cons.mpr ⟨fun z m => (List.mem_cons.mp m).elim (fun e => e ▸ h.1)
      fun m => cmpTrans h.1 ((List.pairwise_cons.mp ih).1 z m),ih⟩

private theorem toSorted : ∀ {l}, Ordered l → Synth.h_hypset_ok l
  | [], _ | [_], _ => trivial
  | x::y::l, h => by
    have h := List.pairwise_cons.mp h
    exact (⟨h.1 y List.mem_cons_self,toSorted h.2⟩ : cmp x y = .lt ∧ Synth.h_hypset_ok (y::l))

theorem hypsetKeeps (l a) (h : Synth.h_hypset_ok a) : Synth.h_hypset_ok (h_list_to_hypset l a) :=
  toSorted (hypOrdered l (ofSorted h))

/- Each name is declared once in a valid context. -/

def Distinct (c : Ctx) := ((tys c).map Prod.fst).Nodup ∧ ((tms c).map Prod.fst).Nodup

private theorem freshName {xs : List (MLString × α)} {n} (h : ¬holds n (fdom (alistToFmap xs))) :
    n ∉ xs.map Prod.fst := fun m => h ((domain n xs).mpr m)

private theorem distinctStep {c u} (h : Distinct c) (step : h_updates u c) : Distinct (u::c) := by
  rcases (Synth.Syntax.updates_cases u c).mp step with
    ⟨_,rfl,_⟩ | ⟨n,a,rfl,fresh,_⟩ | ⟨ws,p,rfl,_,_,_,fresh,nd⟩ | ⟨k,n,rfl,fresh⟩ |
    ⟨a,n,p,r,_,rfl,_,_,fn,fa,fr,ne⟩
  · exact h
  · exact ⟨h.1,List.nodup_cons.mpr ⟨freshName fresh,h.2⟩⟩
  · refine ⟨h.1,?_⟩
    have names : (h_consts_of_upd (.ConstSpec ws p)).map Prod.fst = ws.map Prod.fst := by
      change (ws.map _).map _ = _
      rw [List.map_map]; rfl
    change ((h_consts_of_upd (.ConstSpec ws p) ++ tms c).map Prod.fst).Nodup
    rw [List.map_append, names]
    exact List.nodup_append.mpr ⟨nd,h.2,fun x m y k e => freshName (fresh x m) (e ▸ k)⟩
  · exact ⟨List.nodup_cons.mpr ⟨freshName fresh,h.1⟩,h.2⟩
  · refine ⟨List.nodup_cons.mpr ⟨freshName fn,h.1⟩,List.nodup_cons.mpr ⟨fun m => ?_,
      List.nodup_cons.mpr ⟨freshName fr,h.2⟩⟩⟩
    rcases List.mem_cons.mp m with e | m
    · exact ne e
    · exact freshName fa m

theorem contextDistinct {c d} (h : Synth.h_extends c d) : Distinct d → Distinct c :=
  match h with
  | .refl => id
  | .head ⟨_,rfl,step⟩ tail => fun hd => distinctStep (contextDistinct tail hd) step

theorem distinctInit : Distinct Synth.h_init_ctxt :=
  ⟨List.nodup_cons.mpr ⟨fun m => absurd (List.mem_singleton.mp m) (by decide : lit "bool" ≠ lit "fun"),
      List.pairwise_singleton _ _⟩,
   List.pairwise_singleton _ _⟩

private theorem suffixKeeps {xs ys : List (MLString × α)} (h : ((ys ++ xs).map Prod.fst).Nodup) :
    Preserves xs (ys ++ xs) := fun n a b =>
  (lookupFirst n a _).mp (distinctLookup h
    (List.mem_append_right _ (lookupMember ((lookupFirst n a xs).mpr b))))

theorem suffixMaps {d c s} (hs : h_STATE (d ++ c) s) :
    Preserves (tys c) (tys (d ++ c)) ∧ Preserves (tms c) (tms (d ++ c)) := by
  have nd := contextDistinct hs.2.1 distinctInit
  have ty : tys (d ++ c) = tys d ++ tys c := by simp [tys]
  have tm : tms (d ++ c) = tms d ++ tms c := by simp [tms]
  rw [Distinct, ty, tm] at nd
  rw [ty, tm]
  exact ⟨suffixKeeps nd.1,suffixKeeps nd.2⟩

theorem typeSuffix {d c s a} (hs : h_STATE (d ++ c) s) (h : h_TYPE c a) : h_TYPE (d ++ c) a :=
  mapType (suffixMaps hs).1 a h
theorem termSuffix {d c s t} (hs : h_STATE (d ++ c) s) (h : h_TERM c t) : h_TERM (d ++ c) t :=
  mapTerm (suffixMaps hs).1 (suffixMaps hs).2 t h

theorem constantTypes {c s} (hs : h_STATE c s) : ∀ p ∈ h_the_term_constants s, h_TYPE c p.2 := by
  intro p m
  rw [hs.2.2.2.1] at m
  have nd := contextDistinct hs.2.1 distinctInit
  exact (contextTheoryOk hs.2.1).1 p.2 ⟨p.1,(lookupFirst _ _ _).mp (distinctLookup nd.2 m)⟩

/- Results of single calls. -/

theorem assocFacts {α} [Nonempty α] {l : List (MLString × α)} {k r s s'} (run : h_assoc k l s = (r,s')) :
    s' = s ∧ (∀ v, r = .success v → (k,v) ∈ l) ∧ ∀ e, r = .failure e → ∀ v, (k,v) ∉ l := by
  rcases assocRun k s l with ⟨v,e,h⟩ | ⟨e,h⟩ <;> cases h.symm.trans run
  · exact ⟨rfl,(fun _ h => by cases h; exact lookupMember e),nofun⟩
  · exact ⟨rfl,nofun,fun _ _ v m => lookupNone.mp e (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

theorem theoremParts {c} : ∀ {t}, h_THM c t → every (h_TERM c) (h_dest_thm t).1 ∧ h_TERM c (h_dest_thm t).2
  | .Sequent l p, h => theoremTerms c l p h
theorem hypParts {c} : ∀ {t}, h_THM c t → every (h_TERM c) (h_hyp t)
  | .Sequent _ _, h => (theoremParts h).1
theorem conclPart {c} : ∀ {t}, h_THM c t → h_TERM c (h_concl t)
  | .Sequent _ _, h => (theoremParts h).2

theorem destTypeYields {c s a} (h : h_TYPE c a) : Yields s (h_dest_type a) fun p =>
    ∃ n l, a = .Tyapp n l ∧ p = (n,l) ∧ every (h_TYPE c) l := by
  cases a <;> rw [h_dest_type]
  · exact .fail _
  · exact .ret ⟨_,_,rfl,rfl,(appOK.mp h).2⟩

theorem destVartypeYields {s a} : Yields s (h_dest_vartype a) fun n => a = .Tyvar n := by
  cases a <;> rw [h_dest_vartype] <;> first | exact .ret rfl | exact .fail _

theorem randYields {c s t} (h : h_TERM c t) : Yields s (h_rand t) (h_TERM c) := by
  cases t <;> rw [h_rand] <;> first | exact .ret h.2.1 | exact .fail _
theorem ratorYields {c s t} (h : h_TERM c t) : Yields s (h_rator t) (h_TERM c) := by
  cases t <;> rw [h_rator] <;> first | exact .ret h.1 | exact .fail _

theorem mkAbsYields {c s v b} (hv : h_TERM c v) (hb : h_TERM c b) :
    Yields s (h_mk_abs (v,b)) fun t => h_TERM c t ∧ t = .Abs v b := by
  cases v <;> rw [h_mk_abs] <;> try exact .fail _
  exact .ret ⟨(Synth.Syntax.term_ok_def.2.2.2 (sigOf c) _ b).mpr ⟨_,_,rfl,hv,hb⟩,rfl⟩

theorem mkConstYields {c s n i} (hs : h_STATE c s) (hi : Types c i) :
    Yields s (h_mk_const (n,i)) (h_TERM c) := by
  rcases mkConstRun n i s with ⟨a,e,run⟩ | ⟨_,_,run⟩
  · exact .exact run (constTerm i (contextTheoryOk hs.2.1) hi
      ((congrArg (lookup · n) hs.2.2.2.1).symm.trans e)).2
  · intro r s' k
    cases run.symm.trans k
    exact ⟨rfl,nofun⟩

theorem mkTypeFacts {c s n l r s'} (run : h_mk_type (n,l) s = (r,s')) (hs : h_STATE c s)
    (hl : every (h_TYPE c) l) : s' = s ∧ (n = lit "fun" ∧ l.length = 2 → ∃ a, r = .success a) ∧
      ∀ a, r = .success a → h_TYPE c a ∧ a = .Tyapp n l := by
  rcases mkTypeRun n l s with ⟨e,h⟩ | ⟨no,_,h⟩ <;> cases h.symm.trans run
  · refine ⟨rfl,fun _ => ⟨_,rfl⟩,fun _ h => ?_⟩
    cases h
    rw [hs.2.2.1] at e
    exact ⟨appOK.mpr ⟨(flookup_eq _ _ _).mpr ((lookupFirst _ _ _).mp e),hl⟩,rfl⟩
  · refine ⟨rfl,fun h => absurd ?_ no,nofun⟩
    rw [h.1, h.2, hs.2.2.1]
    exact (lookupFirst _ _ _).mpr ((flookup_eq _ _ _).mp (standardSig hs.2.1).1)

theorem mkCombFacts {c f x s r s'} (run : h_mk_comb (f,x) s = (r,s')) (hf : h_TERM c f)
    (hx : h_TERM c x) (hs : h_STATE c s) :
    s' = s ∧ (∀ e, r = .failure e → ∀ b, ¬h_term_type f = h_mk_fun_ty (h_term_type x) b) ∧
      ∀ t, r = .success t → h_TERM c t ∧ t = .Comb f x := by
  rw [(termTypeOk c f ⟨hs.2.1,hf⟩).1, (termTypeOk c x ⟨hs.2.1,hx⟩).1]
  rcases mkCombRun hf hx hs with ⟨b,e,h⟩ | ⟨no,_,h⟩ <;> cases h.symm.trans run
  · exact ⟨rfl,nofun,fun _ h => by cases h; exact ⟨combTerm (standardSig hs.2.1) hf hx e,rfl⟩⟩
  · exact ⟨rfl,fun _ _ => no,nofun⟩

theorem mkEqFacts {c x y s r s'} (run : h_mk_eq (x,y) s = (r,s')) (hx : h_TERM c x)
    (hy : h_TERM c y) (hs : h_STATE c s) :
    s' = s ∧ (∀ e, r = .failure e → ¬h_term_type x = h_term_type y) ∧
      ∀ t, r = .success t → t = .Comb (.Comb (equals (h_term_type x)) x) y ∧ h_TERM c t := by
  rw [(termTypeOk c x ⟨hs.2.1,hx⟩).1, (termTypeOk c y ⟨hs.2.1,hy⟩).1]
  rcases mkEqRun hx hy hs with ⟨e,h⟩ | ⟨no,_,h⟩ <;> cases h.symm.trans run
  · exact ⟨rfl,nofun,fun _ h => by cases h; exact ⟨rfl,eqTerm (standardSig hs.2.1) hx hy e⟩⟩
  · exact ⟨rfl,fun _ _ => no,nofun⟩

theorem instAuxFacts {c e i t s s' r} (good : Types c i) (ht : h_TERM c t) (hs : h_STATE c s)
    (run : h_inst_aux e i t s = (r,s')) : s' = s ∧ Inputs.excCase r
      (fun u => h_INST_CORE e i t = .result u) fun x =>
        h_hol_exn_CASE x (fun _ => False) fun u => h_INST_CORE e i t = .clash u := by
  have h := (instAux (standardSig hs.2.1) good t ht e s).symm.trans run
  cases k : h_INST_CORE e i t <;> rw [k] at h <;> cases h <;> exact ⟨rfl,rfl⟩

/- Updates with no result, and the type definition with two theorems. -/

theorem Grows.unit {c s} {m : M H_hol_refs Unit H_hol_exn} {P : Ctx → Unit → Prop}
    (h : Grows c s m P) (hs : h_STATE c s) :
    pairCase (m s) fun r s' => Inputs.excCase r
      (fun _ => ∃ u, h_STATE (u::c) s' ∧ ∀ t, h_THM c t → h_THM (u::c) t) fun _ => s' = s := by
  rcases h with ⟨e,run⟩ | ⟨a,u,run,step,_⟩ <;> rw [run]
  · exact (rfl : s = s)
  · exact ⟨u,recordedState hs step,liftThm (contextTheoryOk hs.2.1) step⟩

theorem Grows.both {c s} {m : M H_hol_refs (H_thm × H_thm) H_hol_exn}
    (h : Grows c s m fun d r => h_THM d r.1 ∧ h_THM d r.2) (hs : h_STATE c s) :
    pairCase (m s) fun r s' => Inputs.excCase r
      (fun r => pairCase r fun a b => ∃ d, h_THM (d ++ c) a ∧ h_THM (d ++ c) b ∧ h_STATE (d ++ c) s' ∧
        ∀ t, h_THM c t → h_THM (d ++ c) t) fun _ => s' = s := by
  rcases h with ⟨e,run⟩ | ⟨a,u,run,step,ok⟩ <;> rw [run]
  · exact (rfl : s = s)
  · exact ⟨[u],ok.1,ok.2,recordedState hs step,liftThm (contextTheoryOk hs.2.1) step⟩

end Hol2Lean.Candle.Monadic.Proof
