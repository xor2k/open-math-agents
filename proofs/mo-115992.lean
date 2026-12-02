import OMAStatements.S_mo_115992

open MeasureTheory

-- The affine integral is adapted from `integral_linear` in proofs/mo-201359.lean.
private theorem integral_linear_sub (x : ℝ) :
    (∫ t in (0 : ℝ)..x, (2 * t - 1)) = x ^ 2 - x := by
  have h : IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t)).intervalIntegrable 0 x
  rw [intervalIntegral.integral_sub h intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨integral_linear_sub, ?_, ?_⟩
  · intro x hx₀ hx₁
    have h : x ^ 2 - x ≤ 0 := by
      nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
    rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (x - 1 / 2)]
  · norm_num [abs_of_nonpos]
