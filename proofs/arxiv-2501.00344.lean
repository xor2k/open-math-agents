import OMAStatements.S_arxiv_2501_00344

open OMA.S_arxiv_2501_00344

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ _
  have hν : 0 < nu τ := by
    unfold nu
    have hlog : 0 < max 1 (Real.log τ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact one_div_pos.mpr (Real.rpow_pos_of_pos hlog _)
  constructor
  · rw [profile, mul_zero, zero_add, ← Real.rpow_mul hν.le]
    norm_num
  · intro x hx
    let b (y : ℝ) : ℝ := (3 / 2 : ℝ) * y + (nu τ) ^ (3 / 2 : ℝ)
    have hb : 0 < b x :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hx) (Real.rpow_pos_of_pos hν _)
    have hb' : HasDerivAt b (3 / 2 : ℝ) x := by
      simpa [b] using
        (((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const ((nu τ) ^ (3 / 2 : ℝ)))
    have hsum : nu τ + profile τ x = b x ^ (2 / 3 : ℝ) := by
      change nu τ + (b x ^ (2 / 3 : ℝ) - nu τ) = _
      ring
    rw [hsum, Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le, one_div, ← Real.rpow_neg hb.le]
    have hderiv := (hb'.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hb.ne')).sub_const (nu τ)
    have hcoef : (3 / 2 : ℝ) * (2 / 3) = 1 := by norm_num
    have hexp : (2 / 3 : ℝ) - 1 = -((2 / 3 : ℝ) * (1 / 2)) := by norm_num
    rw [hcoef, one_mul, hexp] at hderiv
    exact hderiv
