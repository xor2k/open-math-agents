import OMAStatements.S_mo_313235

open OMA.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hlo hhi
  have hL : 0 < L := lt_trans Real.pi_pos hlo
  constructor
  · have hq_nonneg : 0 ≤ Real.pi / L :=
      div_nonneg Real.pi_pos.le hL.le
    have hq_lt : Real.pi / L < 1 := by
      apply (div_lt_iff₀ hL).2
      simpa only [one_mul] using hlo
    have hsum : 0 < 1 + Real.pi / L := by linarith
    have hprod := mul_pos (sub_pos.mpr hq_lt) hsum
    nlinarith only [hprod]
  · intro n hn
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : L ≤ (n : ℝ) * Real.pi :=
      le_trans hhi.le (mul_le_mul_of_nonneg_right hn' Real.pi_pos.le)
    have hq_ge : 1 ≤ ((n : ℝ) * Real.pi) / L := by
      apply (le_div_iff₀ hL).2
      simpa only [one_mul] using hnum
    have hsum : 0 ≤ ((n : ℝ) * Real.pi) / L + 1 := by linarith
    have hprod := mul_nonneg (sub_nonneg.mpr hq_ge) hsum
    nlinarith only [hprod]
