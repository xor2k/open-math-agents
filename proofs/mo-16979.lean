import OMAStatements.S_mo_16979

open OMA.S_mo_16979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16979.main) := by
  classical
  intro h
  let TX : Set (Set Unit) := {∅}
  let TY : Set (Set Bool) := {s | ∃ b : Bool, s = {b}}
  have hY : HalfCond TY := by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb⟩ := hS
      refine ⟨{b}, ⟨b, rfl⟩, ?_⟩
      have hi : ({b} : Set Bool) ∩ S = {b} :=
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hb)
      have hcard : S.ncard ≤ (Set.univ : Set Bool).ncard :=
        Set.ncard_le_ncard (Set.subset_univ S)
      simpa [hi] using hcard
    · have hEmpty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      exact ⟨{false}, ⟨false, rfl⟩, by simp [hEmpty]⟩
  obtain ⟨A, B, hcover, hrows, hcols⟩ := h Unit Bool TX TY (Or.inr hY)
  have hrow (b : Bool) : ((), b) ∈ A := by
    have hc : {x : Unit | (x, b) ∈ B} = ∅ := by
      simpa [TX] using hcols b
    have hnb : ((), b) ∉ B := by
      intro hb
      have hm : () ∈ {x : Unit | (x, b) ∈ B} := hb
      rw [hc] at hm
      exact hm
    have hm : ((), b) ∈ A ∪ B := by
      rw [hcover]
      exact Set.mem_univ _
    exact hm.resolve_right hnb
  obtain ⟨b, hb⟩ := hrows ()
  have hm : (!b) ∈ ({b} : Set Bool) := by
    rw [← hb]
    exact hrow (!b)
  cases b <;> simp at hm
