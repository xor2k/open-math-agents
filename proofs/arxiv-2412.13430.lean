import OMAStatements.S_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430

private theorem hasSecondMoment_mix {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasSecondMoment μ)
    (hν : HasSecondMoment ν) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  have hμ_prob : IsProbabilityMeasure μ := hμ.1
  have hν_prob : IsProbabilityMeasure ν := hν.1
  refine ⟨⟨?_⟩, ?_⟩
  · rw [mix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr ht₁), add_sub_cancel, ENNReal.ofReal_one]
  · simp only [mix, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.2,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hD hformula μ ν hμ hν
  let σ := signedDiff μ ν hμ hν
  have hfinite : IsFiniteMeasure σ.variation :=
    σ.totalVariation_eq_variation ▸ (inferInstance : IsFiniteMeasure σ.totalVariation)
  rw [hformula μ ν hμ hν]
  change |∫ t in (0 : ℝ)..1, signedIntegral σ (D (mix t μ ν))| ≤
    sSup (derivativeNorms D) * σ.totalVariation.real univ
  rw [← Real.norm_eq_abs]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖signedIntegral σ (D (mix t μ ν))‖ ≤
        sSup (derivativeNorms D) * σ.totalVariation.real univ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hmix := hasSecondMoment_mix hμ hν ht.1.le ht.2
    have hpoint : ∀ x, ‖D (mix t μ ν) x‖ ≤ sSup (derivativeNorms D) := by
      intro x
      rw [Real.norm_eq_abs]
      exact le_csSup hD ⟨mix t μ ν, hmix, x, rfl⟩
    simpa only [signedIntegral, ContinuousLinearMap.opNorm_mul, mul_one,
      SignedMeasure.totalVariation_eq_variation] using
      VectorMeasure.norm_integral_le_of_norm_le_const
        (μ := σ) (B := ContinuousLinearMap.mul ℝ ℝ) (ae_of_all _ hpoint)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
