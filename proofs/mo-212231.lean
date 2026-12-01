import OMAStatements.S_mo_212231

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_212231.main := by
  intro Ω m P _ F B hB hcont hzero a ha ha₁ μ ν hμ hν
  let φ (t : ℝ) : ℝ := (t - (1 - a)) / a
  have hφ_mono : Monotone φ := fun _ _ hst =>
    div_le_div_of_nonneg_right (sub_le_sub_right hst _) ha.le
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const a
  have hφ₀ : φ 0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  have hφ₁ : φ 1 = 1 := by
    dsimp [φ]
    rw [show 1 - (1 - a) = a by ring, div_self ha.ne']
  let G : Filtration ℝ m := ⟨fun t => F (φ t), fun _ _ hst => F.mono (hφ_mono hst),
    fun t => F.le (φ t)⟩
  let X (t : ℝ) (w : Ω) : ℝ := B (φ t) w
  refine ⟨G, X, ⟨fun t => hB.stronglyMeasurable (φ t),
    fun _ _ hst => hB.condExp_ae_eq (hφ_mono hst)⟩, ?_, hzero _ hφ₀, ?_, ?_⟩
  · filter_upwards [hcont] with w hw
    exact hw.comp hφ_cont
  · simpa only [X, hφ₁] using hμ
  · apply hν.congr
    filter_upwards [hcont] with w hw
    have hvanish : (∫ t in φ 0..0, B t w) = 0 := by
      calc
        (∫ t in φ 0..0, B t w) = ∫ t in φ 0..0, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hφ₀] at ht
          exact hzero t ht.2 w
        _ = 0 := intervalIntegral.integral_zero
    have htrim : (∫ t in φ 0..1, B t w) = ∫ t in (0 : ℝ)..1, B t w := by
      simpa only [hvanish, zero_add] using
        (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hw.intervalIntegrable (φ 0) 0) (hw.intervalIntegrable 0 1)).symm
    calc
      (∫ t in (0 : ℝ)..1, X t w) = a * ∫ t in φ 0..1, B t w := by
        simpa only [X, φ, ← sub_div, smul_eq_mul, show (1 - (1 - a)) / a = 1 from hφ₁]
          using (intervalIntegral.integral_comp_div_sub (a := 0) (b := 1)
            (fun t => B t w) ha.ne' ((1 - a) / a))
      _ = a * ∫ t in (0 : ℝ)..1, B t w := by rw [htrim]
