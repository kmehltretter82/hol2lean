import Hol2Lean.Parmove.Defs

/- A direct proof. Each step of the functional algorithm preserves an
   invariant and the combined effect of the remaining and emitted moves.
   HOL4 instead relates it to two nondeterministic step relations. -/
namespace Hol2Lean.Parmove

variable {α : Type u} {β : Type v}

/-- Each source in the chain is the next destination. -/
def Chain : List (α × α) → Prop
  | [] | [_] => True
  | (_, s) :: (d, s') :: p => s = d ∧ Chain ((d, s') :: p)

theorem Chain.tail {m : α × α} : ∀ {p}, Chain (m :: p) → Chain p
  | [], _ => trivial
  | _ :: _, h => h.2

theorem Chain.last {d s s' : α} : ∀ {p}, Chain (p ++ [(d, s)]) → Chain (p ++ [(d, s')])
  | [], _ => trivial
  | [_], h => ⟨h.1, trivial⟩
  | _ :: _ :: _, h => ⟨h.1, Chain.last (p := _ :: _) h.2⟩

/-- Every source but the last is a later destination. -/
theorem Chain.source {m : α × α} {e : α × α} : ∀ {p}, Chain (p ++ [e]) → m ∈ p →
    m.2 ∈ (p ++ [e]).tail.map Prod.fst
  | [], _, h => nomatch h
  | [_], h, hm => by simp at hm; subst hm; simp [h.1]
  | a :: b :: p, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [h.1]
    · have := Chain.source (p := b :: p) h.2 hm
      simp at this ⊢; exact .inr this

variable [DecidableEq α]

theorem parsem_cons (d s : α) (μ : List (α × α)) (ρ : α → β) (h : d ∉ μ.map Prod.fst) :
    parsem ((d, s) :: μ) ρ = update d (ρ s) (parsem μ ρ) := by
  suffices ∀ (f : α → β), ((μ.map Prod.fst).zip (μ.map (ρ ∘ Prod.snd))).foldl
      (fun f p => update p.1 p.2 f) (update d (ρ s) f) =
      update d (ρ s) (((μ.map Prod.fst).zip (μ.map (ρ ∘ Prod.snd))).foldl
        (fun f p => update p.1 p.2 f) f) from this ρ
  induction μ with
  | nil => intro f; rfl
  | cons m μ ih =>
    intro f
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have swap : update m.1 (ρ m.2) (update d (ρ s) f) = update d (ρ s) (update m.1 (ρ m.2) f) := by
      funext x; grind [update]
    simpa [swap] using ih h.2 (update m.1 (ρ m.2) f)

/-- With distinct destinations, each one receives its source's old value. -/
theorem parsem_mem {μ : List (α × α)} (hw : windmill μ) {d s : α} (h : (d, s) ∈ μ) (ρ : α → β) :
    parsem μ ρ d = ρ s := by
  induction μ with
  | nil => cases h
  | cons m μ ih =>
    simp only [windmill, List.map_cons, List.nodup_cons] at hw
    rw [show m = (m.1, m.2) from rfl, parsem_cons _ _ _ _ hw.1]
    have := @ih hw.2
    have : (d, s) ∈ μ → d ∈ μ.map Prod.fst := fun h => List.mem_map.mpr ⟨_, h, rfl⟩
    grind [update]

theorem parsem_other {μ : List (α × α)} (hw : windmill μ) {x : α} (h : x ∉ μ.map Prod.fst)
    (ρ : α → β) : parsem μ ρ x = ρ x := by
  induction μ with
  | nil => rfl
  | cons m μ ih =>
    simp only [windmill, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hw h
    rw [show m = (m.1, m.2) from rfl, parsem_cons _ _ _ _ hw.1]
    have := ih hw.2 h.2
    grind [update]

/-- The value `v` that register `x` should hold after the moves. -/
def Gives (μ : List (α × α)) (ρ : α → β) (x : α) (v : β) : Prop :=
  (∃ s, (x, s) ∈ μ ∧ v = ρ s) ∨ ((∀ s, (x, s) ∉ μ) ∧ v = ρ x)

theorem parsem_eq {μ : List (α × α)} (hw : windmill μ) {ρ : α → β} {x v} (h : Gives μ ρ x v) :
    parsem μ ρ x = v := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨h, rfl⟩
  · exact parsem_mem hw hs ρ
  · exact parsem_other hw (by simpa using h) ρ

theorem parsem_gives {μ : List (α × α)} (hw : windmill μ) (ρ : α → β) (x : α) :
    Gives μ ρ x (parsem μ ρ x) := by
  by_cases h : ∃ s, (x, s) ∈ μ
  · obtain ⟨s, hs⟩ := h
    exact .inl ⟨s, hs, parsem_mem hw hs ρ⟩
  · exact .inr ⟨by simpa using h, parsem_other hw (by simpa using h) ρ⟩

theorem seqsem_append (l₁ l₂ : List (α × α)) (ρ : α → β) :
    seqsem (l₁ ++ l₂) ρ = seqsem l₂ (seqsem l₁ ρ) := by
  induction l₁ generalizing ρ with
  | nil => rfl
  | cons m l₁ ih => exact ih _

structure Inv (st : State α) : Prop where
  nodup : windmill (st.1 ++ st.2.1)
  waiting : ∀ m ∈ st.1, m.1.isSome ∧ m.2.isSome
  dests : ∀ m ∈ st.2.1, m.1.isSome
  sources : ∀ m ∈ st.2.1.dropLast, m.2.isSome
  chain : Chain st.2.1

/-- The effect of the emitted moves followed by the remaining ones. -/
def sem (st : State α) (ρ : Option α → β) : Option α → β :=
  parsem (st.1 ++ st.2.1) (seqsem st.2.2.reverse ρ)

-- Standard Lean needs more than the default limit for the last case.
set_option maxHeartbeats 800000 in
theorem step (st : State α) (h : Inv st) :
    Inv (fstep st) ∧ ∀ ρ : Option α → β, eqenv (sem (fstep st) ρ) (sem st ρ) := by
  -- It suffices to compare the two effects register by register.
  suffices Inv (fstep st) ∧ ∀ (ρ : Option α → β) x v, x.isSome →
      Gives (st.1 ++ st.2.1) (seqsem st.2.2.reverse ρ) x v →
      Gives ((fstep st).1 ++ (fstep st).2.1) (seqsem (fstep st).2.2.reverse ρ) x v from
    ⟨this.1, fun ρ x hx => parsem_eq this.1.nodup (this.2 ρ x _ hx (parsem_gives h.nodup _ x))⟩
  obtain ⟨hn, hw, hd, hs, hc⟩ := h
  match st with
  | ([], [], l) => exact ⟨⟨hn, hw, hd, hs, hc⟩, fun _ _ _ _ h => h⟩
  | ((d, s) :: t, [], l) =>
    simp only [fstep]
    split
    · subst s
      refine ⟨⟨?_, ?_, hd, hs, hc⟩, ?_⟩ <;> simp_all [windmill, Gives] <;> grind
    · refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;>
        simp_all [windmill, Gives, List.nodup_append] <;> grind
  | (t, (d, s) :: b, l) =>
    simp only [fstep]
    rcases splitAtPki_cases (fun p : Option α × Option α => decide (p.2 = d)) (extend t d s b l) t with
      ⟨l₁, ⟨e, e'⟩, l₂, rfl, he, -, eq⟩ | ⟨hr, eq⟩ <;> rw [eq]
    · simp only [decide_eq_true_eq] at he
      subst he
      refine ⟨⟨?_, ?_, ?_, ?_, ⟨rfl, hc⟩⟩, ?_⟩ <;>
        simp_all [windmill, Gives, extend, List.nodup_append] <;> grind
    · rcases List.eq_nil_or_concat b with rfl | ⟨b, ⟨d', s'⟩, hb⟩
      · refine ⟨⟨?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;>
          simp_all [windmill, Gives, extend, List.nodup_append, seqsem_append, seqsem, update] <;>
          grind
      · rw [List.concat_eq_append] at hb
        subst hb
        replace hs : ∀ m ∈ (d, s) :: b, m.2.isSome := by
          simpa only [← List.cons_append, List.dropLast_concat] using hs
        have src := fun m (hm : m ∈ b) => Chain.source (m := m) (p := (d, s) :: b) hc
          (List.mem_cons_of_mem _ hm)
        have hc' : Chain (b ++ [(d', s')]) := Chain.tail hc
        by_cases hl : s' = d
        · have := Chain.last (s' := none) hc'
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun ρ x v hx hg => ?_⟩
          rotate_right
          · -- The saved copy of d is read by the last move only.
            rcases hg with ⟨a, ha, rfl⟩ | ⟨ha, rfl⟩ <;>
              simp_all [windmill, Gives, extend, List.nodup_append, seqsem_append, seqsem, update]
            · rcases ha with ha | ⟨rfl, rfl⟩ | ha | ⟨rfl, rfl⟩
              · exact .inl ⟨a, by grind⟩
              · grind
              · exact .inl ⟨a, by grind⟩
              · exact .inl ⟨none, by grind⟩
            · grind
          all_goals
            simp_all [windmill, extend, List.nodup_append] <;> grind
        · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
            simp_all [windmill, Gives, extend, List.nodup_append, seqsem_append, seqsem, update] <;>
            grind

theorem run (st : State α) (h : Inv st) :
    (pmov st).1 = [] ∧ (pmov st).2.1 = [] ∧
      ∀ ρ : Option α → β, eqenv (sem (pmov st) ρ) (sem st ρ) := by
  induction st using pmov.induct with
  | case1 l => simp [pmov, eqenv]
  | case2 m t b l ih | case3 m b l ih =>
    have next := step (β := β) _ h
    have := ih next.1
    rw [pmov]
    exact ⟨this.1, this.2.1, fun ρ r hr => (this.2.2 ρ r hr).trans (next.2 ρ r hr)⟩

theorem correct : Correct.{u, v} := by
  intro α β _ xs hw ρ r hr
  have h := run (β := β) (xs.map fun (x, y) => (some x, some y), [], []) {
    nodup := by simpa [windmill, List.Nodup, List.pairwise_map] using hw
    waiting := by simp; grind
    dests := by simp
    sources := by simp
    chain := trivial }
  have := h.2.2 ρ r hr
  simpa [sem, h.1, h.2.1, parsem, seqsem, parmove] using this

#print axioms correct

end Hol2Lean.Parmove
