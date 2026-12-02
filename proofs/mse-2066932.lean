import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    set s := Real.sqrt 2 with hs_def
    have hs : s ^ 2 = 2 := by rw [hs_def, Real.sq_sqrt (by norm_num)]
    have hs_pos : 0 < s := by rw [hs_def]; positivity
    have hsum : (1 + s) ^ 2 = 3 + 2 * s := by
      linear_combination hs
    have hden : (1 + s) ^ 4 = 17 + 12 * s := by
      calc
        (1 + s) ^ 4 = ((1 + s) ^ 2) ^ 2 := by ring
        _ = (3 + 2 * s) ^ 2 := by rw [hsum]
        _ = 17 + 12 * s := by linear_combination 4 * hs
    have hu : 9 * (1 - 2 * s) ^ 2 / (1 + s) ^ 4 = 2241 - 1584 * s := by
      apply (div_eq_iff (by positivity)).2
      rw [hden]
      linear_combination 19044 * hs
    have hv : 3 / (4 * s) * (1 + s) = 3 * (2 + s) / 8 := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (by positivity)).2
      linear_combination -(3 / 2) * hs
    constructor
    · rw [hu]
      linear_combination (1584 : ℝ) ^ 2 * hs
    · rw [hv]
      linear_combination (9 / 2) * hs
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  · calc
      256 * (3 * Real.sqrt (Real.sqrt 11) / 4) ^ 4 =
          81 * ((Real.sqrt (Real.sqrt 11)) ^ 2) ^ 2 := by ring
      _ = 891 := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg 11), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
        norm_num
