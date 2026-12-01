import OMAStatements.S_mo_363511

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal
open OMA.S_mo_363511 (differenceKernel)

private theorem kernel_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ≥0) :
    0 ≤ differenceKernel t s := by
  have hexp : Real.exp (-t * (s : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) s.coe_nonneg)
  exact div_nonneg (sub_nonneg.mpr hexp) ht.le

private theorem kernel_le {t : ℝ} (ht : 0 < t) (s : ℝ≥0) :
    differenceKernel t s ≤ (s : ℝ) := by
  unfold differenceKernel
  apply (div_le_iff₀ ht).2
  linarith [Real.add_one_le_exp (-t * (s : ℝ))]

private theorem kernel_measurable (t : ℝ) : Measurable (differenceKernel t) := by
  unfold differenceKernel
  fun_prop

private theorem kernel_integrable (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) : Integrable (differenceKernel t) μ := by
  refine (integrable_const (1 / t)).mono_nonneg (kernel_measurable t).aestronglyMeasurable
    (ae_of_all μ (kernel_nonneg ht)) (ae_of_all μ fun s => ?_)
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) ht.le

private theorem kernel_tendsto (s : ℝ≥0) :
    Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
  have h : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * (s : ℝ))) (s : ℝ) 0 := by
    simpa using (((hasDerivAt_id' (x := (0 : ℝ))).neg.mul_const (s : ℝ)).exp.const_sub 1)
  simpa [differenceKernel, smul_eq_mul, div_eq_mul_inv, mul_comm] using h.tendsto_slope_zero_right

theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB hdom
  have coe_meas : Measurable (fun s : ℝ≥0 => (s : ℝ)) := by fun_prop
  have coe_nonneg (μ : Measure ℝ≥0) : 0 ≤ᵐ[μ] (fun s : ℝ≥0 => (s : ℝ)) :=
    ae_of_all μ fun s => s.coe_nonneg
  have pos_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hB₁ : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine (hB.add (integrable_const 1)).mono_nonneg coe_meas.aestronglyMeasurable
      (coe_nonneg μB) (ae_of_all μB fun s => ?_)
    change (s : ℝ) ≤ (s : ℝ) ^ 2 + 1
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hB_fin : (∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μB) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (coe_nonneg μB)).mp hB₁.hasFiniteIntegral
  have hkernel_bound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫⁻ s, ENNReal.ofReal (differenceKernel t s) ∂μA) ≤
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μB := by
    filter_upwards [pos_t] with t ht
    calc
      (∫⁻ s, ENNReal.ofReal (differenceKernel t s) ∂μA) ≤
          ∫⁻ s, ENNReal.ofReal (differenceKernel t s) ∂μB := by
        rw [← ofReal_integral_eq_lintegral_ofReal (kernel_integrable μA ht)
            (ae_of_all μA (kernel_nonneg ht)),
          ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable μB ht)
            (ae_of_all μB (kernel_nonneg ht))]
        exact ENNReal.ofReal_le_ofReal (hdom t ht)
      _ ≤ _ := lintegral_mono fun s => ENNReal.ofReal_le_ofReal (kernel_le ht s)
  have hmoment : (∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μA) ≤
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (s : ℝ) ∂μB := by
    have hlim (s : ℝ≥0) :
        (𝓝[>] (0 : ℝ)).liminf (fun t => ENNReal.ofReal (differenceKernel t s)) =
          ENNReal.ofReal (s : ℝ) :=
      ((ENNReal.continuous_ofReal.tendsto (s : ℝ)).comp (kernel_tendsto s)).liminf_eq
    calc
      _ = ∫⁻ s, (𝓝[>] (0 : ℝ)).liminf (fun t => ENNReal.ofReal (differenceKernel t s)) ∂μA :=
        lintegral_congr fun s => (hlim s).symm
      _ ≤ (𝓝[>] (0 : ℝ)).liminf (fun t => ∫⁻ s, ENNReal.ofReal (differenceKernel t s) ∂μA) :=
        lintegral_liminf_le fun t => ENNReal.measurable_ofReal.comp (kernel_measurable t)
      _ ≤ _ := by
        simpa only [liminf_const] using (liminf_le_liminf hkernel_bound)
  have hA₁ : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA :=
    ⟨coe_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (coe_nonneg μA)).mpr (hmoment.trans_lt hB_fin)⟩
  refine ⟨hA₁, ?_, ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ))
      (Eventually.of_forall fun t => (kernel_measurable t).aestronglyMeasurable)
      (pos_t.mono fun t ht => ae_of_all μA fun s => ?_) hA₁ (ae_of_all μA kernel_tendsto)
    rw [Real.norm_of_nonneg (kernel_nonneg ht s)]
    exact kernel_le ht s
  · rw [integral_eq_lintegral_of_nonneg_ae (coe_nonneg μA) hA₁.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (coe_nonneg μB) hB₁.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB_fin.ne hmoment
