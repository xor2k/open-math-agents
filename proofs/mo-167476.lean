import OMAStatements.S_mo_167476

open MeasureTheory
open OMA.S_mo_167476

/-- One factor of the noise kernel is bounded by a Gaussian in the observation.
After cancellation, the remaining factor integrates against the latent law to one. -/
theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro ν _ M a c ha hc hsupport
  have hNoisePos (t : ℝ) : 0 < noise a c t := mul_pos hc (Real.exp_pos _)
  have hExp (w : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (-(a * (w - x) ^ 2))) ν := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(a * (w - x) ^ 2))) := by fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (sq_nonneg _)))
  have hNoiseInt (w : ℝ) : Integrable (fun x ↦ noise a c (w - x)) ν :=
    (hExp w).const_mul c
  have hMargPos (w : ℝ) : 0 < marginal ν a c w := by
    change 0 < ∫ x : ℝ, c * Real.exp (-(a * (w - x) ^ 2)) ∂ν
    rw [integral_const_mul]
    exact mul_pos hc (integral_exp_pos (hExp w))
  have hNoiseMeas : Measurable (fun p : ℝ × ℝ ↦ noise a c (p.1 - p.2)) := by
    unfold noise
    fun_prop
  -- adapted from `conv_measurable` in proofs/Constant1a.mem_Ioc_c1a.lean
  have hMargMeas : Measurable (marginal ν a c) :=
    hNoiseMeas.stronglyMeasurable.integral_prod_right'.measurable
  let bound (w : ℝ) := (c * Real.exp (a * M ^ 2)) * Real.exp (-(a / 2) * w ^ 2)
  have hBoundInt : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)).const_mul _
  refine hBoundInt.mono' ?_ ?_
  · have hJoint : Measurable (fun p : ℝ × ℝ ↦
        (noise a c (p.1 - p.2) / marginal ν a c p.1) ^ 2 * marginal ν a c p.1) :=
      ((hNoiseMeas.div (hMargMeas.comp measurable_fst)).pow_const 2).mul
        (hMargMeas.comp measurable_fst)
    exact hJoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · filter_upwards with w
    have hKernelNonneg (x : ℝ) :
        0 ≤ (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w :=
      mul_nonneg (sq_nonneg _) (hMargPos w).le
    rw [Real.norm_of_nonneg (integral_nonneg hKernelNonneg)]
    calc
      _ ≤ ∫ x, (bound w / marginal ν a c w) * noise a c (w - x) ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ hKernelNonneg)
          ((hNoiseInt w).const_mul _) ?_
        filter_upwards [hsupport] with x hx
        have hx2 : x ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs x]
          gcongr
        have hsquare : w ^ 2 / 2 - M ^ 2 ≤ (w - x) ^ 2 := by
          nlinarith [sq_nonneg (w - 2 * x)]
        have hexp : -(a * (w - x) ^ 2) ≤ a * M ^ 2 + -(a / 2) * w ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hsquare ha.le
          linarith
        have hpoint : noise a c (w - x) ≤ bound w := by
          unfold noise bound
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc.le
        calc
          _ = (noise a c (w - x) / marginal ν a c w) * noise a c (w - x) := by
            rw [pow_two, mul_assoc, div_mul_cancel₀ _ (hMargPos w).ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((div_le_div_iff_of_pos_right (hMargPos w)).mpr hpoint) (hNoisePos _).le
      _ = bound w := by
        rw [integral_const_mul, ← marginal, div_mul_cancel₀ _ (hMargPos w).ne']
