import OMAStatements.S_mo_322728

open MeasureTheory ProbabilityTheory
open scoped BigOperators

private theorem gaussian_quadratic_moment (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x ^ 2) ∂gaussianReal 0 1) =
      Real.sqrt (Real.pi / (1 / 2 - t)) / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  -- adapted from `gaussPDF_eq` in erdos-521.lean
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have h (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    simp only [hpdf, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, mul_comm, ← div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q _ hpq hδ μ a ha hrange
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let f : (Fin d → ℝ) → ℝ := fun x ↦ Real.exp (δ * ∑ i, (x i) ^ 2)
  have hf_pos (x : Fin d → ℝ) : 0 < f x := Real.exp_pos _
  have hf_meas : AEStronglyMeasurable f μ := by
    have hf_cont : Continuous f := by unfold f; fun_prop
    exact hf_cont.aestronglyMeasurable
  have hf_power (x : Fin d → ℝ) :
      f x ^ p = ∏ i, Real.exp ((p * δ) * (x i) ^ 2) := by
    dsimp only [f]
    rw [← Real.exp_mul, mul_comm (δ * ∑ i, (x i) ^ 2) p, ← mul_assoc,
      Finset.mul_sum, Real.exp_sum]
  have hmoment :
      (∫ x, f x ^ p ∂μ) =
        (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    simp_rw [hf_power]
    change (∫ x : Fin d → ℝ, ∏ i, Real.exp ((p * δ) * (x i) ^ 2)
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_pow (fun x : ℝ ↦ Real.exp ((p * δ) * x ^ 2)),
      gaussian_quadratic_moment, Fintype.card_fin]
  have hf_lp : MemLp f (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hf_meas (by simp [hpq.pos]) (by simp)).mp
    simp_rw [ENNReal.toReal_ofReal hpq.nonneg, Real.norm_of_nonneg (hf_pos _).le]
    apply Integrable.of_integral_ne_zero
    rw [hmoment]
    have : 0 < 1 / 2 - p * δ := sub_pos.mpr hδ
    positivity
  have ha_bound : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := by
    filter_upwards [hrange] with x hx
    simpa [Real.norm_of_nonneg hx.1] using hx.2
  have ha_lp : MemLp a (ENNReal.ofReal q) μ := MemLp.of_bound ha 1 ha_bound
  have ha_int : Integrable a μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound ha 1 ha_bound)
  have ha_nonneg : 0 ≤ᵐ[μ] a := hrange.mono fun _ hx ↦ hx.1
  have ha_power_nonneg : 0 ≤ᵐ[μ] fun x ↦ a x ^ q :=
    ha_nonneg.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have ha_power_le : (∫ x, a x ^ q ∂μ) ≤ ∫ x, a x ∂μ :=
    integral_mono_of_nonneg ha_power_nonneg ha_int
      (hrange.mono fun _ hx ↦ Real.rpow_le_self_of_le_one hx.1 hx.2 hpq.symm.lt.le)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all μ fun x ↦ (hf_pos x).le) ha_nonneg hf_lp ha_lp
  rw [hmoment] at hholder
  refine hholder.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg_of_ae ha_power_nonneg) ha_power_le
      (div_nonneg zero_le_one hpq.symm.nonneg)) (by positivity))
