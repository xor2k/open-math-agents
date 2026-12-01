import OMAStatements.S_mo_365958

open MeasureTheory ProbabilityTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_365958.main := by
  classical
  -- At each time the density is changed only at a Lebesgue-null singleton.
  let p (t y : ℝ) : ℝ :=
    if y = 1 then (if t = 1 then 1 else 0) else gaussianPDFReal 0 (Real.toNNReal t) y
  refine ⟨p, ?_, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
  · intro t ht
    have hae : p t =ᵐ[volume] gaussianPDFReal 0 (Real.toNNReal t) := by
      filter_upwards [volume.ae_ne (1 : ℝ)] with y hy
      simp [p, hy]
    refine ⟨?_, (integrable_gaussianPDFReal _ _).congr hae.symm, ?_⟩
    · intro y
      by_cases hy : y = 1
      · by_cases ht' : t = 1 <;> simp [p, hy, ht']
      · simpa [p, hy] using gaussianPDFReal_nonneg 0 (Real.toNNReal t) y
    · intro B _
      have hv : Real.toNNReal t ≠ 0 := by
        simpa [Real.toNNReal_eq_zero] using ht
      rw [gaussianReal_apply_eq_integral 0 hv B, integral_congr_ae (ae_restrict_of_ae hae)]
  · -- The time integrand vanishes away from the single time s = 1.
    have hzero (x : ℝ) :
        (∫ s in (0 : ℝ)..1, 1 / s * p s 1 * p (1 - s) (x - 1)) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [volume.ae_ne (1 : ℝ)] with s hs _
          simp [p, hs]
        _ = 0 := by simp
    rw [show p 1 1 = 1 by simp [p], funext hzero]
    let : (nhdsWithin (1 : ℝ) (Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
    intro h
    exact zero_ne_one (tendsto_const_nhds_iff.mp h)
