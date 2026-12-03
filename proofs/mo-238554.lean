import OMAStatements.S_mo_238554

open MeasureTheory Set Real

theorem OMA.solution : type_of% @OMA.S_mo_238554.main := by
  intro n m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : (∫ x : ℝ in Ioi 0, x ^ n * (Real.exp (-x)) ^ m) =
      ∫ x : ℝ in Ioi 0, x ^ (n : ℝ) * Real.exp (-(m : ℝ) * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    rw [Real.rpow_natCast, Real.rpow_one, ← Real.exp_nat_mul]
    ring_nf
  rw [h1, integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm_pos]
  rw [div_one, div_one, div_one, mul_one]
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg hm_pos.le]
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring
