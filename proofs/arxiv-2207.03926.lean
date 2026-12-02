import OMAStatements.S_arxiv_2207_03926

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_2207_03926

private theorem expMeasure_one_Iic {y : ℝ} (hy : 0 ≤ y) :
    expMeasure 1 (Iic y) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one, if_pos hy, one_mul]

private theorem lgumbel_map_exp : lgumbel.map Real.exp = expMeasure 1 := by
  ext s hs
  have hpre : MeasurableSet (Real.exp ⁻¹' s) := Real.measurable_exp hs
  have himage : Real.exp '' (Real.exp ⁻¹' s) = s ∩ Ioi 0 := by
    rw [Set.image_preimage_eq_inter_range, Real.range_exp]
  have hzero : expMeasure 1 (s \ Ioi 0) = 0 := by
    apply measure_mono_null (sdiff_subset_compl s (Ioi 0))
    rw [compl_Ioi, expMeasure_one_Iic le_rfl]
    simp
  have hsupport : expMeasure 1 (s ∩ Ioi 0) = expMeasure 1 s := by
    simpa only [hzero, add_zero] using
      (measure_inter_add_sdiff (μ := expMeasure 1) s (measurableSet_Ioi (a := 0)))
  rw [Measure.map_apply Real.measurable_exp hs, ← hsupport, lgumbel,
    withDensity_apply _ hpre, expMeasure, gammaMeasure,
    withDensity_apply _ (hs.inter measurableSet_Ioi), ← himage]
  change (∫⁻ x in Real.exp ⁻¹' s, ENNReal.ofReal (lgumbelPDF x)) =
    ∫⁻ y in Real.exp '' (Real.exp ⁻¹' s), exponentialPDF 1 y
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := Real.exp) hpre
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  apply lintegral_congr
  intro x
  rw [lgumbelPDF, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
    exponentialPDF_of_nonneg (Real.exp_pos x).le, abs_of_pos (Real.exp_pos x),
    ← ENNReal.ofReal_mul (Real.exp_pos x).le]
  simp only [one_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  have : IsProbabilityMeasure (lgumbel.map Real.exp) :=
    lgumbel_map_exp.symm ▸ isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure lgumbel := Measure.isProbabilityMeasure_of_map Real.exp
  have hcdf (x : ℝ) : lgumbel (Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
    have hpre : Real.exp ⁻¹' Iic (Real.exp x) = Iic x := by
      ext y
      exact Real.exp_le_exp
    rw [← hpre, ← Measure.map_apply Real.measurable_exp measurableSet_Iic,
      lgumbel_map_exp, expMeasure_one_Iic (Real.exp_pos x).le, lgumbelCDF]
  refine ⟨inferInstance, hcdf, ?_, lgumbel_map_exp, ?_⟩
  · intro x
    have hpoint : lgumbel {x} = 0 :=
      (withDensity_absolutelyContinuous _ _) (measure_singleton x)
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
      measure_univ, measure_congr (Iio_ae_eq_Iic' hpoint), hcdf, lgumbelCDF,
      ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top
      (by simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Real.exp_pos x).le)))
  · intro x hx hx₁
    have hinv : 1 < 1 / x := one_lt_one_div hx hx₁
    rw [lgumbelCDF, Real.exp_log (Real.log_pos hinv), Real.exp_neg,
      Real.exp_log (zero_lt_one.trans hinv)]
    simp
