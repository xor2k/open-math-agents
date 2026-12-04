import OMAStatements.S_mo_84305
open OMA.S_mo_84305

theorem OMA.solution : type_of% @OMA.S_mo_84305.main := by
  intro V _ _ E
  have hedge (P : Setoid V) (x y : V) (he : (x, y) ∈ E)
      (hp : partition E ≤ P) : P.r x y := by
    apply hp
    change (weakGraph E).Reachable x y
    by_cases h : x = y
    · subst y
      exact ⟨SimpleGraph.Walk.nil⟩
    · have ha : (weakGraph E).Adj x y := ⟨h, Or.inl he⟩
      exact ⟨SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil⟩
  have hcounts (P : Setoid V) [DecidableRel P.r]
      (hp : partition E ≤ P) : inside E P = E.card ∧ outside E P = 0 := by
    constructor
    · unfold inside
      rw [Finset.filter_true_of_mem]
      intro e he
      exact hedge P e.1 e.2 he hp
    · unfold outside
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := Finset.mem_filter.mp he
      exact h.2 (hedge P e.1 e.2 h.1 hp)
  refine ⟨(hcounts (partition E) le_rfl).1, (hcounts (partition E) le_rfl).2, ?_⟩
  intro P _
  constructor
  · intro hc
    have hmem (x y : V) (he : (x, y) ∈ E) : P.r x y := by
      by_contra hn
      have hz : (E.filter (fun e => ¬ P e.1 e.2)) = ∅ :=
        Finset.card_eq_zero.mp hc.2
      have hm : (x, y) ∈ E.filter (fun e => ¬ P e.1 e.2) :=
        Finset.mem_filter.mpr ⟨he, hn⟩
      rw [hz] at hm
      exact Finset.notMem_empty _ hm
    intro x y hxy
    change (weakGraph E).Reachable x y at hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact P.iseqv.refl _
    | cons ha w ih =>
        apply P.iseqv.trans _ ih
        rcases ha.2 with he | he
        · exact hmem _ _ he
        · exact P.iseqv.symm (hmem _ _ he)
  · exact hcounts P
