import OMAStatements.S_mo_437064

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

/-- Completing the square factors the joint density of a draw and the difference
of two independent Gaussian draws into the marginal and conditional densities. -/
private lemma gaussianPDF_mul_shift (v : ℝ≥0) (hv : v ≠ 0) (x d : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  have hv_real : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hexp :
      -x ^ 2 / (2 * (v : ℝ)) + -(x + d) ^ 2 / (2 * (v : ℝ)) =
        -d ^ 2 / (2 * (2 * (v : ℝ))) + -(x - -d / 2) ^ 2 / (2 * ((v : ℝ) / 2)) := by
    field_simp
    ring
  have hnorm :
      (√(2 * π * (v : ℝ)))⁻¹ * (√(2 * π * (v : ℝ)))⁻¹ =
        (√(2 * π * (2 * (v : ℝ))))⁻¹ * (√(2 * π * ((v : ℝ) / 2)))⁻¹ := by
    simp only [← mul_inv_rev]
    rw [← Real.sqrt_mul (show 0 ≤ 2 * π * (v : ℝ) by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * π * ((v : ℝ) / 2) by positivity)]
    congr 2
    ring
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  simp only [← Real.exp_add, hexp, hnorm]

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hf_cdf : Monotone (S_mo_437064.cdf v) := by
    intro a b hab
    exact measure_mono (Iic_subset_Iic.mpr hab)
  have hf_shift : Measurable (fun x : ℝ => S_mo_437064.cdf v (x + d)) :=
    hf_cdf.measurable.comp (measurable_id.add_const d)
  have hf : Measurable f := hf_shift.pow_const r
  have hconv : S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    have hv_half : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
    have hpdf : Measurable (gaussianPDF (-d / 2) (v / 2)) := measurable_gaussianPDF _ _
    change S_mo_437064.convolution v r d =
      C * (∫⁻ x, f x ∂gaussianReal (-d / 2) (v / 2))
    rw [gaussianReal_of_var_ne_zero _ hv_half,
      lintegral_withDensity_eq_lintegral_mul _ hpdf hf]
    unfold S_mo_437064.convolution
    rw [← lintegral_const_mul C (hpdf.mul hf)]
    apply lintegral_congr
    intro x
    change gaussianPDF 0 v x * ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * f x) =
      C * (gaussianPDF (-d / 2) (v / 2) x * f x)
    calc
      _ = (r + 1 : ℕ) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * f x := by
        ac_rfl
      _ = _ := by
        rw [gaussianPDF_mul_shift v hv x d]
        dsimp only [C]
        ac_rfl
  refine ⟨hconv, ?_⟩
  intro S hS
  rw [hconv]
  constructor
  · exact mul_le_mul_right (setLIntegral_le_lintegral S f) C
  · have hf_le_one (x : ℝ) : f x ≤ 1 :=
      pow_le_one₀ bot_le (prob_le_one (μ := gaussianReal 0 v))
    have htail : (∫⁻ x in Sᶜ, f x ∂ν) ≤ ν Sᶜ := by
      rw [← setLIntegral_one Sᶜ]
      exact lintegral_mono hf_le_one
    rw [← lintegral_add_compl (μ := ν) f hS, mul_add]
    gcongr
