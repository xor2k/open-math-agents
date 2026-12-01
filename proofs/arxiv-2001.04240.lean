import OMAStatements.S_arxiv_2001_04240

open OMA.S_arxiv_2001_04240

private theorem integral_cosh_sq (u : ℝ) :
    (∫ s in 0..u, Real.cosh s ^ 2) = (u + Real.sinh u * Real.cosh u) / 2 := by
  have hDeriv (s : ℝ) :
      HasDerivAt (fun x : ℝ => (x + Real.sinh x * Real.cosh x) / 2)
        (Real.cosh s ^ 2) s := by
    have hValue : (1 + (Real.cosh s * Real.cosh s + Real.sinh s * Real.sinh s)) / 2 =
        Real.cosh s ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq s]
    rw [← hValue]
    exact ((hasDerivAt_id s).add ((Real.hasDerivAt_sinh s).mul
      (Real.hasDerivAt_cosh s))).div_const 2
  have hCont : Continuous (fun s : ℝ => Real.cosh s ^ 2) := Real.continuous_cosh.pow 2
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hDeriv s) (hCont.intervalIntegrable 0 u)

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_04240.main := by
  intro τ r hτ hτr
  rcases eq_or_lt_of_le hτr with rfl | hτr
  · simp [bridgeArea, div_self hτ.ne', div_self (pow_ne_zero 2 hτ.ne')]
  have hr : 0 < r := hτ.trans hτr
  have hx : 1 < r / τ := (lt_div_iff₀ hτ).2 (by simpa using hτr)
  set q := Real.sqrt ((r / τ) ^ 2 - 1)
  have hq : q ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [sq_nonneg (r / τ - 1)])).ne'
  have hDeriv : deriv (height τ) r = q⁻¹ := by
    have h := ((Real.hasDerivAt_arcosh hx).comp r ((hasDerivAt_id r).div_const τ)).const_mul τ
    change HasDerivAt (height τ) (τ * (q⁻¹ * (1 / τ))) r at h
    rw [show τ * (q⁻¹ * (1 / τ)) = q⁻¹ by field_simp] at h
    exact h.deriv
  have hRatio : 1 - τ ^ 2 / r ^ 2 = ((r / τ) ^ 2 - 1) / (r / τ) ^ 2 := by
    field_simp
  have hSqrt : Real.sqrt (1 - τ ^ 2 / r ^ 2) = q / (r / τ) := by
    rw [hRatio, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_pos (div_pos hr hτ)]
  rw [bridgeArea, integral_cosh_sq, Real.sinh_arcosh hx.le, Real.cosh_arcosh hx.le,
    hSqrt, hDeriv, height]
  change 4 * Real.pi * τ ^ 2 * ((Real.arcosh (r / τ) + q * (r / τ)) / 2) =
    q / (r / τ) * (2 * (Real.pi * r ^ 2) + 2 * Real.pi * r *
      (τ * Real.arcosh (r / τ)) * q⁻¹)
  field_simp
  ring
