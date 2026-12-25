import OMAStatements.S_mo_425839

open OMA.S_mo_425839
open scoped Topology Real ContDiff

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_425839.main := by
  intro E X _ _ _ _ _ F C c M hF hC hc hpoly hcone
  set w : ℝ → ℝ := fun τ => ((1 + |τ|) ^ 2)⁻¹ with hw
  have hwi : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine h.congr (Eventually.of_forall fun τ => ?_)
    have h0 : (0 : ℝ) ≤ 1 + ‖τ‖ := by positivity
    simp only [hw]
    rw [Real.rpow_neg h0, Real.rpow_two, Real.norm_eq_abs]
  set box : E → Set ℝ := fun ξ => Set.Icc (-(‖ξ‖ / c)) (‖ξ‖ / c) with hbox
  set B : ℝ → ℝ := fun r => C * (1 + r / c + r) ^ M with hB
  set bd : E → ℝ → ℝ := fun ξ τ => C * w τ + (box ξ).indicator (fun _ => B ‖ξ‖) τ with hbd
  have hB0 : ∀ r, 0 ≤ r → 0 ≤ B r := fun r hr => by
    have : 0 ≤ r / c := div_nonneg hr hc.le
    simp only [hB]
    positivity
  have hdom : ∀ ξ τ, ‖F (τ, ξ)‖ ≤ bd ξ τ := by
    intro ξ τ
    have h1 : 0 ≤ C * w τ := by
      simp only [hw]
      positivity
    by_cases h : τ ∈ box ξ
    · have h2 : |τ| ≤ ‖ξ‖ / c := abs_le.mpr h
      have h3 : ‖F (τ, ξ)‖ ≤ B ‖ξ‖ :=
        (hpoly τ ξ).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) M) hC)
      simp only [hbd, Set.indicator_of_mem h]
      linarith
    · have h2 : ‖ξ‖ / c < |τ| := lt_of_not_ge fun hle => h (abs_le.mp hle)
      have h3 : ‖ξ‖ ≤ c * |τ| := by
        rw [div_lt_iff₀ hc, mul_comm] at h2
        exact h2.le
      simp only [hbd, Set.indicator_of_notMem h, add_zero]
      exact hcone τ ξ h3
  have hind : ∀ ξ, Integrable ((box ξ).indicator (fun _ : ℝ => B ‖ξ‖)) := fun ξ => by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [hbox])
  have hbi : ∀ ξ, Integrable (bd ξ) := fun ξ => (hwi.const_mul C).add (hind ξ)
  have hsl : ∀ ξ : E, Continuous (fun τ => F (τ, ξ)) := fun ξ =>
    hF.comp (continuous_id.prodMk continuous_const)
  have hI : ∀ ξ, Integrable (fun τ => F (τ, ξ)) := fun ξ =>
    (hbi ξ).mono' (hsl ξ).aestronglyMeasurable (Eventually.of_forall (hdom ξ))
  refine ⟨hI, ?_, ?_, ?_⟩
  · set J : ℝ := ∫ τ, w τ with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun τ => by
      simp only [hw]
      positivity
    refine ⟨C * J + 2 / c * C * (1 / c + 1) ^ M, fun ξ => ?_⟩
    have h1 : ‖∫ τ, F (τ, ξ)‖ ≤ ∫ τ, bd ξ τ :=
      norm_integral_le_of_norm_le (hbi ξ) (Eventually.of_forall (hdom ξ))
    have h2 : ∫ τ, bd ξ τ = C * J + 2 * (‖ξ‖ / c) * B ‖ξ‖ := by
      simp only [hbd]
      rw [integral_add (hwi.const_mul C) (hind ξ), integral_const_mul,
        integral_indicator_const _ measurableSet_Icc]
      have h0 : 0 ≤ ‖ξ‖ / c := by positivity
      rw [Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    set r := ‖ξ‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have hc' : 0 ≤ 1 / c := by positivity
    have h3 : B r ≤ C * (1 / c + 1) ^ M * (1 + r) ^ M := by
      simp only [hB]
      rw [mul_assoc, ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ hC
      have h4 : 0 ≤ r / c := div_nonneg hr0 hc.le
      apply pow_le_pow_left₀ (by positivity)
      have e : (1 / c + 1) * (1 + r) = 1 + r / c + r + 1 / c := by ring
      linarith
    have h5 : (1 : ℝ) ≤ (1 + r) ^ (M + 1) := one_le_pow₀ (by linarith)
    have h6 : 2 * (r / c) * B r ≤ 2 / c * C * (1 / c + 1) ^ M * (1 + r) ^ (M + 1) := by
      have e : 2 / c * C * (1 / c + 1) ^ M * (1 + r) ^ (M + 1)
          = (2 * ((1 + r) / c)) * (C * (1 / c + 1) ^ M * (1 + r) ^ M) := by
        rw [pow_succ]
        ring
      rw [e]
      have h7 : r / c ≤ (1 + r) / c := div_le_div_of_nonneg_right (by linarith) hc.le
      have h8 : 0 ≤ (1 + r) / c := div_nonneg (by linarith) hc.le
      exact mul_le_mul (by linarith) h3 (hB0 r hr0) (by linarith)
    have h9 : C * J ≤ C * J * (1 + r) ^ (M + 1) := le_mul_of_one_le_right (mul_nonneg hC hJ0) h5
    calc _ ≤ C * J + 2 * (r / c) * B r := h1.trans_eq h2
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add h9 h6
  · rw [continuous_iff_continuousAt]
    intro ξ₀
    set R := ‖ξ₀‖ + 1 with hR
    set bd' : ℝ → ℝ := fun τ => C * w τ + (Set.Icc (-(R / c)) (R / c)).indicator (fun _ => B R) τ with hbd'
    have hbi' : Integrable bd' := by
      refine (hwi.const_mul C).add ?_
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
    have hev : ∀ᶠ ξ in 𝓝 ξ₀, ‖ξ‖ ≤ R := by
      have : ∀ᶠ ξ in 𝓝 ξ₀, ‖ξ‖ < R := continuous_norm.continuousAt.eventually_lt_const (by simp [hR])
      exact this.mono fun _ h => h.le
    refine continuousAt_of_dominated (bound := bd')
      (Eventually.of_forall fun ξ => (hsl ξ).aestronglyMeasurable) ?_ hbi'
      (Eventually.of_forall fun τ => (hF.comp (continuous_const.prodMk continuous_id)).continuousAt)
    filter_upwards [hev] with ξ hξ
    refine Eventually.of_forall fun τ => (hdom ξ τ).trans ?_
    have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
    have hdiv : ‖ξ‖ / c ≤ R / c := div_le_div_of_nonneg_right hξ hc.le
    have hBm : B ‖ξ‖ ≤ B R := by
      simp only [hB]
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀
      · have : 0 ≤ ‖ξ‖ / c := div_nonneg hξ0 hc.le
        linarith
      · linarith
    simp only [hbd, hbd']
    refine add_le_add le_rfl ?_
    have hsub : box ξ ⊆ Set.Icc (-(R / c)) (R / c) := Set.Icc_subset_Icc (by linarith) hdiv
    exact (Set.indicator_le_indicator (show B ‖ξ‖ ≤ B R from hBm)).trans
      (Set.indicator_le_indicator_of_subset hsub (fun _ => hB0 R (hξ0.trans hξ)) τ)
  · intro χ hχ hχ1 hχ0 ξ
    refine tendsto_integral_filter_of_dominated_convergence (fun τ => ‖F (τ, ξ)‖)
      (Eventually.of_forall fun ε => ((hχ.comp (continuous_const.mul continuous_id)).smul
        (hsl ξ)).aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall fun τ => ?_) (hI ξ).norm
      (Eventually.of_forall fun τ => ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)
    · have h : Tendsto (fun ε : ℝ => χ (ε * τ) • F (τ, ξ)) (𝓝 0) (𝓝 (χ (0 * τ) • F (τ, ξ))) :=
        ((hχ.comp (continuous_id.mul continuous_const)).smul continuous_const).tendsto 0
      rwa [zero_mul, hχ0, one_smul] at h
