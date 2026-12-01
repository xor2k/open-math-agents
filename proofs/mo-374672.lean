import OMAStatements.S_mo_374672

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374672.main) := by
  rintro ⟨F, _, _, hF, hbound⟩
  have hden : 0 < F 1 + 2 := by linarith [hF 1]
  have ha : 0 < 1 / (F 1 + 2) := one_div_pos.mpr hden
  have ha_le : 1 / (F 1 + 2) ≤ 1 := (div_le_one hden).2 (by linarith [hF 1])
  have hmetric : |1 / (F 1 + 2) - 1| ≤ 1 / (1 : ℝ) := by
    rw [div_one]
    exact abs_le.mpr ⟨by linarith only [ha], by linarith only [ha_le]⟩
  have h := hbound 1 (1 / (F 1 + 2)) 1 (by norm_num) ha (by norm_num) hmetric
  simp only [one_pow, one_mul, div_one, one_div_div] at h
  linarith only [le_trans (le_abs_self _) h]
