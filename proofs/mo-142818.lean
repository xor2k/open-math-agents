import OMAStatements.S_mo_142818

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 6, by norm_num, by norm_num, ?_⟩
  intro x hx
  obtain ⟨hx₅, hx₆⟩ := Set.mem_Ioo.mp hx
  have hx₀ : 0 ≤ x := by linarith
  have hsq : x ^ 2 ≤ 36 := calc
    x ^ 2 ≤ (6 : ℝ) ^ 2 := pow_le_pow_left₀ hx₀ hx₆.le 2
    _ = 36 := by norm_num
  -- The cubic is (x - 5) * (x ^ 2 + 5 * x - 87) - 35.
  have hfactor : x ^ 2 + 5 * x - 87 ≤ 0 := by linarith
  have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₅.le) hfactor
  intro ⟨s, _, hs⟩
  nlinarith only [hprod, hs, sq_nonneg s]
