import OMAStatements.S_mse_4263930

open OMA.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  rcases le_total ((2 : ℤ) ^ r) t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    have ha : 0 ≤ (2 : ℤ) ^ r := by positivity
    have hsum : 0 ≤ m + (2 : ℤ) ^ r :=
      add_nonneg (ha.trans (le_of_lt hm.1)) ha
    have hgap : 0 ≤ t - m - 1 := by
      have hup := hm.2
      omega
    nlinarith only [mul_nonneg hgap hsum]
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hsum : 0 ≤ m + t :=
      add_nonneg (le_of_lt (ht.trans hm.1)) (le_of_lt ht)
    have hgap : 0 ≤ (2 : ℤ) ^ r - m - 1 := by
      have hup := hm.2
      omega
    nlinarith only [mul_nonneg hgap hsum]
