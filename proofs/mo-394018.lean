import OMAStatements.S_mo_394018

open MeasureTheory

/-- The error per unit mass is bounded by the first variation remainder and the
oscillation of the density on the support of the perturbation. -/
theorem OMA.solution : type_of% @OMA.S_mo_394018.main := by
  intro J y k x₀ hk hvariation ε hε
  obtain ⟨δJ, hδJ, hsmall⟩ := hvariation (ε / 2) (half_pos hε)
  obtain ⟨δk, hδk, hnear⟩ := Metric.continuousAt_iff.mp hk (ε / 2) (half_pos hε)
  refine ⟨min δJ δk, lt_min hδJ hδk, ?_⟩
  intro h hh hkh hnonneg hsupp hmass hmass_lt
  have habs (x : ℝ) : |h x| = h x := abs_of_nonneg (hnonneg x)
  have hrem := hsmall h hh
  simp only [habs] at hrem
  specialize hrem (hmass_lt.trans_le (min_le_left _ _))
  -- adapted from `tendsto_integral_mul_testFunction_of_tendsto_setIntegral_abs` in proofs/erdos-1040.lean
  have hlocal : |(∫ x, k x * h x) - k x₀ * (∫ x, h x)| ≤ ε / 2 * (∫ x, h x) := by
    rw [← integral_const_mul (k x₀), ← integral_sub hkh (hh.const_mul (k x₀)),
      ← integral_const_mul (ε / 2), ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hh.const_mul (ε / 2))
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : |x - x₀| < min δJ δk
    · have hkx : |k x - k x₀| < ε / 2 := by
        rw [← Real.dist_eq]
        apply hnear
        rw [Real.dist_eq]
        exact hx.trans_le (min_le_right _ _)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, habs x]
      exact mul_le_mul_of_nonneg_right hkx.le (hnonneg x)
    · simp [hsupp x (le_of_not_gt hx)]
  have htotal : |J (y + h) - J y - k x₀ * (∫ x, h x)| ≤ ε * (∫ x, h x) := by
    calc
      _ ≤ |J (y + h) - J y - (∫ x, k x * h x)| +
          |(∫ x, k x * h x) - k x₀ * (∫ x, h x)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  calc
    _ = |(J (y + h) - J y - k x₀ * (∫ x, h x)) / (∫ x, h x)| := by
      rw [sub_div (J (y + h) - J y), mul_div_cancel_right₀ _ hmass.ne']
    _ ≤ ε := by
      rw [abs_div, abs_of_pos hmass, div_le_iff₀ hmass]
      exact htotal
