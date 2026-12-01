import OMAStatements.S_mo_51408

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_51408.main) := by
  intro h
  obtain ⟨p, hp_nonneg, _, _, hp_zero, _⟩ := h (-1) 0
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hp_nonneg_zero := hp_nonneg 0 hzero
  rw [hp_zero] at hp_nonneg_zero
  exact (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) hp_nonneg_zero
