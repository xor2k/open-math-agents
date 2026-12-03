import OMAStatements.S_mo_239682

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hsum : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    have h1 : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ∑ j ∈ Finset.range n, r ^ j := by
      simp_rw [pow_add, Finset.mul_sum]
    rw [h1, geom_sum_eq hr1]
  have hnorm_r1 : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdenom_pos : 0 < (n : ℝ) * ‖r - 1‖ := mul_pos hn_pos hnorm_r1
  rw [hsum, norm_div, norm_mul, norm_div, norm_pow, hr, one_pow, one_mul, Complex.norm_natCast]
  have hnum : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖
      _ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le (r ^ n) 1
      _ = 1 + 1 := by simp [hr]
      _ = 2 := by norm_num
  rw [div_div, mul_comm ‖r - 1‖ (n : ℝ)]
  exact div_le_div_of_nonneg_right hnum hdenom_pos.le
