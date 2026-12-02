import OMAStatements.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hf_nonneg x hx
  have hweighted : Continuous (fun t : ℝ => f t * Real.exp (Real.exp (x * t))) := by
    fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul hf).intervalIntegrable _ _)
    (hweighted.intervalIntegrable _ _) ?_
  intro t ht
  have hinner : 1 ≤ Real.exp (x * t) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hx ht.1)
  rw [mul_comm (Real.exp 1) (f t)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hinner) (hf_nonneg t ht)
