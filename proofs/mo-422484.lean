import OMAStatements.S_mo_422484

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal NNReal

namespace OMA.Mo422484

open S_mo_422484

noncomputable section

private def mixture (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • (gaussianReal 2 v + gaussianReal (-2) v)

private instance (v : ℝ≥0) : IsProbabilityMeasure (mixture v) where
  measure_univ := by
    simp only [mixture, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

private def mixturePDF (v : ℝ≥0) (x : ℝ) : ℝ :=
  (1 / 2) * (gaussianPDFReal 2 v x + gaussianPDFReal (-2) v x)

private lemma mixturePDF_pos {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < mixturePDF v x := by
  have hp := gaussianPDFReal_pos 2 v x hv
  have hm := gaussianPDFReal_pos (-2) v x hv
  unfold mixturePDF
  positivity

private lemma density_mixturePDF {v : ℝ≥0} (hv : v ≠ 0) :
    density volume (mixturePDF v) = mixture v := by
  have h (a : ℝ) : density volume (gaussianPDFReal a v) = gaussianReal a v :=
    (gaussianReal_of_var_ne_zero a hv).symm
  unfold density mixturePDF mixture
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)]
  change volume.withDensity (ENNReal.ofReal (1 / 2) • (gaussianPDF 2 v + gaussianPDF (-2) v)) = _
  rw [withDensity_smul _ ((measurable_gaussianPDF _ _).add (measurable_gaussianPDF _ _)),
    withDensity_add_left (measurable_gaussianPDF _ _)]
  exact congrArg (ENNReal.ofReal (1 / 2) • ·) (congrArg₂ (· + ·) (h 2) (h (-2)))

private lemma mixture_conv (v : ℝ≥0) :
    mixture v ∗ gaussianReal 0 1 = mixture (v + 1) := by
  simp [mixture, Measure.conv_smul_left, Measure.add_conv, gaussianReal_conv_gaussianReal]

private def toComplex : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

private def law (v : ℝ≥0) : Measure ℂ :=
  ((mixture v).prod (gaussianReal 0 v)).map toComplex

private instance (v : ℝ≥0) : IsProbabilityMeasure (law v) :=
  Measure.isProbabilityMeasure_map toComplex.measurable.aemeasurable

private def pdf (v : ℝ≥0) (z : ℂ) : ℝ :=
  mixturePDF v z.re * gaussianPDFReal 0 v z.im

private lemma pdf_pos {v : ℝ≥0} (hv : v ≠ 0) (z : ℂ) : 0 < pdf v z :=
  mul_pos (mixturePDF_pos hv _) (gaussianPDFReal_pos _ _ _ hv)

private lemma contDiff_gaussianPDF (a : ℝ) (v : ℝ≥0) :
    ContDiff ℝ 2 (gaussianPDFReal a v) := by
  unfold gaussianPDFReal
  fun_prop

private lemma contDiff_pdf (v : ℝ≥0) : ContDiff ℝ 2 (pdf v) := by
  have hmix : ContDiff ℝ 2 (mixturePDF v) :=
    contDiff_const.mul ((contDiff_gaussianPDF 2 v).add (contDiff_gaussianPDF (-2) v))
  exact (hmix.comp Complex.reCLM.contDiff).mul
    ((contDiff_gaussianPDF 0 v).comp Complex.imCLM.contDiff)

private lemma density_pdf {v : ℝ≥0} (hv : v ≠ 0) :
    density volume (pdf v) = law v := by
  have hm : Measurable (fun x => ENNReal.ofReal (mixturePDF v x)) := by
    unfold mixturePDF
    exact ((measurable_gaussianPDFReal _ _).add (measurable_gaussianPDFReal _ _)).const_mul _
      |>.ennreal_ofReal
  rw [law, ← density_mixturePDF hv, gaussianReal_of_var_ne_zero 0 hv]
  unfold density
  rw [prod_withDensity hm (measurable_gaussianPDF 0 v)]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable (fun z : ℝ × ℝ => f (toComplex z)) := hf.comp toComplex.measurable
  have hmul : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (mixturePDF v z.1) * gaussianPDF 0 v z.2) :=
    (hm.comp measurable_fst).mul ((measurable_gaussianPDF 0 v).comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ (contDiff_pdf v).continuous.measurable.ennreal_ofReal hf,
    lintegral_map hf toComplex.measurable, lintegral_withDensity_eq_lintegral_mul _ hmul hf']
  rw [Complex.volume_preserving_equiv_real_prod.symm.lintegral_map_equiv
    ((fun x => ENNReal.ofReal (pdf v x)) * f)]
  refine lintegral_congr fun z => ?_
  change ENNReal.ofReal (mixturePDF v z.1 * gaussianPDFReal 0 v z.2) * f (toComplex z) =
    ENNReal.ofReal (mixturePDF v z.1) * ENNReal.ofReal (gaussianPDFReal 0 v z.2) * f (toComplex z)
  rw [ENNReal.ofReal_mul (mixturePDF_pos hv _).le]

private lemma stdGaussian_product :
    stdGaussian ℂ = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map toComplex := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI,
    ← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
    Measure.map_map toComplex.measurable MeasurableEquiv.finTwoArrow.measurable]
  congr 1
  funext x
  apply Complex.ext
  · simp [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, toComplex,
      Complex.equivRealProdCLM_symm_apply, Complex.mul_re]
  · simp [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, toComplex,
      Complex.equivRealProdCLM_symm_apply, Complex.mul_im]

private lemma prod_conv (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂] :
    (μ₁.prod μ₂) ∗ (ν₁.prod ν₂) = (μ₁ ∗ ν₁).prod (μ₂ ∗ ν₂) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hprod (a : ℝ × ℝ) :
      ∫⁻ b, f (a + b) ∂(ν₁.prod ν₂) =
        ∫⁻ b₁, ∫⁻ b₂, f (a.1 + b₁, a.2 + b₂) ∂ν₂ ∂ν₁ :=
    lintegral_prod _ (by fun_prop)
  have hconv (a : ℝ) : ∫⁻ b, f (a, b) ∂(μ₂ ∗ ν₂) =
      ∫⁻ a₂, ∫⁻ b₂, f (a, a₂ + b₂) ∂ν₂ ∂μ₂ :=
    Measure.lintegral_conv (by fun_prop)
  rw [Measure.lintegral_conv hf, lintegral_prod f hf.aemeasurable]
  simp_rw [hprod, hconv]
  rw [lintegral_prod _ (by fun_prop), Measure.lintegral_conv (by fun_prop)]
  refine lintegral_congr fun a => ?_
  exact lintegral_lintegral_swap (by fun_prop)

private lemma law_conv (v : ℝ≥0) : law v ∗ stdGaussian ℂ = law (v + 1) := by
  rw [law, stdGaussian_product, ← Measure.map_conv_continuousLinearMap,
    prod_conv, mixture_conv, gaussianReal_conv_gaussianReal, add_zero, law]

private def normalizer (v : ℝ≥0) : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹

private def logMix (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log (normalizer v) - (x ^ 2 + 4) / (2 * v) +
    Real.log (Real.cosh (2 * x / v))

private def logCentered (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.log (normalizer v) - x ^ 2 / (2 * v)

private lemma log_pdf {v : ℝ≥0} (hv : v ≠ 0) :
    (fun z => Real.log (pdf v z)) =
      (fun z => (logMix v ∘ Complex.reCLM) z + (logCentered v ∘ Complex.imCLM) z) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hk : 0 < normalizer v := by
    unfold normalizer
    positivity
  have hmix (x : ℝ) : mixturePDF v x =
      normalizer v * Real.exp (-(x ^ 2 + 4) / (2 * v)) * Real.cosh (2 * x / v) := by
    have hp : -(x - 2) ^ 2 / (2 * v) = -(x ^ 2 + 4) / (2 * v) + 2 * x / v := by
      field_simp
      ring
    have hm : -(x - (-2)) ^ 2 / (2 * v) = -(x ^ 2 + 4) / (2 * v) + -(2 * x / v) := by
      field_simp
      ring
    unfold mixturePDF gaussianPDFReal
    change (1 / 2) * (normalizer v * Real.exp _ + normalizer v * Real.exp _) = _
    rw [hp, hm, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  funext z
  change Real.log (mixturePDF v z.re * gaussianPDFReal 0 v z.im) = _
  rw [Real.log_mul (mixturePDF_pos hv _).ne' (gaussianPDFReal_pos _ _ _ hv).ne', hmix]
  change Real.log (_ * _ * _) + Real.log (normalizer v * Real.exp (-(z.im - 0) ^ 2 / (2 * v))) =
    logMix v z.re + logCentered v z.im
  rw [Real.log_mul (mul_pos hk (Real.exp_pos _)).ne' (Real.cosh_pos _).ne',
    Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_mul hk.ne' (Real.exp_pos _).ne']
  simp only [Real.log_exp, sub_zero, logMix, logCentered]
  ring

private lemma contDiff_logCentered (v : ℝ≥0) : ContDiff ℝ 2 (logCentered v) := by
  unfold logCentered
  fun_prop

private lemma contDiff_logMix (v : ℝ≥0) : ContDiff ℝ 2 (logMix v) := by
  have h : ContDiff ℝ 2 (fun x : ℝ => Real.cosh (2 * x / (v : ℝ))) :=
    Real.contDiff_cosh.comp (by fun_prop)
  unfold logMix
  exact ContDiff.add (by fun_prop) (h.log fun x => (Real.cosh_pos _).ne')

private lemma hasDerivAt_logQuad {v : ℝ≥0} (hv : v ≠ 0) (c x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (normalizer v) - (y ^ 2 + c) / (2 * v))
      (-x / (v : ℝ)) x := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have h := ((((hasDerivAt_id' (x := x)).fun_pow 2).add_const c).div_const (2 * (v : ℝ))).const_sub
    (Real.log (normalizer v))
  have he : -(2 * x / (2 * (v : ℝ))) = -x / v := by
    field_simp
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, he] using h

private lemma iteratedDeriv_logCentered {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (logCentered v) x = -1 / (v : ℝ) := by
  have hd : deriv (logCentered v) = fun y : ℝ => -y / (v : ℝ) := by
    funext y
    have h := hasDerivAt_logQuad hv 0 y
    simp only [add_zero] at h
    exact h.deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
  exact ((hasDerivAt_id' (x := x)).neg.div_const (v : ℝ)).deriv

private lemma iteratedDeriv_logMix {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    iteratedDeriv 2 (logMix v) x =
      -1 / (v : ℝ) + (2 / (v : ℝ)) ^ 2 / Real.cosh (2 * x / v) ^ 2 := by
  have hlin (y : ℝ) : HasDerivAt (fun t : ℝ => 2 * t / (v : ℝ)) (2 / (v : ℝ)) y := by
    simpa only [mul_one] using (((hasDerivAt_id' (x := y)).const_mul 2).div_const (v : ℝ))
  have hd : deriv (logMix v) = fun y : ℝ => -y / (v : ℝ) +
      Real.sinh (2 * y / v) / Real.cosh (2 * y / v) * (2 / (v : ℝ)) := by
    funext y
    have h := (hasDerivAt_logQuad hv 4 y).add
      (((Real.hasDerivAt_cosh _).comp y (hlin y)).log (Real.cosh_pos _).ne')
    convert h.deriv using 1
    · rfl
    · dsimp [Function.comp_def]
      ring
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
  have hquot := (Real.hasDerivAt_sinh (2 * x / v)).div
    (Real.hasDerivAt_cosh (2 * x / v)) (Real.cosh_pos _).ne'
  simp only [← pow_two, Real.cosh_sq_sub_sinh_sq] at hquot
  have h := ((hasDerivAt_id' (x := x)).neg.div_const (v : ℝ)).add
    ((hquot.comp x (hlin x)).mul_const (2 / (v : ℝ)))
  convert h.deriv using 1
  · rfl
  · ring

private lemma curvature_pdf {v : ℝ≥0} (hv : v ≠ 0) (z u : ℂ) :
    curvature (pdf v) z u =
      ((1 / (v : ℝ)) - (2 / (v : ℝ)) ^ 2 / Real.cosh (2 * z.re / v) ^ 2) * u.re ^ 2 +
        (1 / (v : ℝ)) * u.im ^ 2 := by
  rw [curvature, log_pdf hv,
    fun_iteratedFDeriv_add_apply ((contDiff_logMix v).comp Complex.reCLM.contDiff).contDiffAt
      ((contDiff_logCentered v).comp Complex.imCLM.contDiff).contDiffAt,
    Complex.reCLM.iteratedFDeriv_comp_right (contDiff_logMix v) z le_rfl,
    Complex.imCLM.iteratedFDeriv_comp_right (contDiff_logCentered v) z le_rfl]
  simp only [add_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_two, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply, iteratedDeriv_logMix hv, iteratedDeriv_logCentered hv]
  ring

private def bound : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight ((-3 : ℝ) • Complex.reCLM) +
    Complex.imCLM.smulRight Complex.imCLM

private lemma bound_apply (u w : ℂ) : bound u w = -3 * u.re * w.re + u.im * w.im := by
  simp [bound, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

end
end OMA.Mo422484

open OMA.Mo422484 OMA.S_mo_422484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422484.main) := by
  intro h
  have h₁ : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have h₂ : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hprob : IsProbabilityMeasure (density volume (pdf 1)) := by
    rw [density_pdf h₁]
    infer_instance
  have hcov (u : ℂ) (hu : u ≠ 0) : 0 < covarianceBilin (stdGaussian ℂ) u u := by
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply]
    exact real_inner_self_pos.mpr hu
  have hsymm (u w : ℂ) : bound u w = bound w u := by
    simp only [bound_apply]
    ring
  have hneg : ∃ u, bound u u < 0 := ⟨1, by norm_num [bound_apply]⟩
  have hpneg : ∃ z u, curvature (pdf 1) z u < 0 :=
    ⟨0, 1, by norm_num [curvature_pdf h₁]⟩
  have hbound (z u : ℂ) : bound u u ≤ curvature (pdf 1) z u := by
    rw [bound_apply, curvature_pdf h₁]
    simp only [NNReal.coe_one, div_one]
    have hcosh := Real.one_le_cosh (2 * z.re)
    have hfrac : 2 ^ 2 / Real.cosh (2 * z.re) ^ 2 ≤ (4 : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [sq_nonneg (Real.cosh (2 * z.re) - 1)]
    have hreal := mul_le_mul_of_nonneg_right (show (-3 : ℝ) ≤
      1 - 2 ^ 2 / Real.cosh (2 * z.re) ^ 2 by linarith) (sq_nonneg u.re)
    nlinarith only [hreal]
  have hconv : density volume (pdf 2) = density volume (pdf 1) ∗ stdGaussian ℂ := by
    rw [density_pdf h₂, density_pdf h₁, law_conv]
    norm_num
  have hresult := h ℂ volume (stdGaussian ℂ) (pdf 1) (pdf 2) bound
    inferInstance inferInstance (integral_id_stdGaussian (E := ℂ)) hcov hsymm hneg
    (contDiff_pdf 1) (pdf_pos h₁) hprob hpneg hbound
    (contDiff_pdf 2) (pdf_pos h₂) hconv 0 Complex.I
  norm_num [bound_apply, curvature_pdf h₂] at hresult
