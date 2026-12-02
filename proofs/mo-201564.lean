import OMAStatements.S_mo_201564

/-- For a base greater than one, the signed differences from its zeroth power
are unbounded below. -/
theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (1 - M)) hx
  have hpow : 1 < x ^ n := (le_max_left _ _).trans_lt hn
  refine ⟨n, ?_, ?_⟩
  · rintro rfl
    simp only [pow_zero, lt_irrefl] at hpow
  · rw [pow_zero, sub_lt_comm]
    exact (le_max_right _ _).trans_lt hn
