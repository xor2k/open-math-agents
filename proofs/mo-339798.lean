import OMAStatements.S_mo_339798
import Mathlib

lemma norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at this
      rw [this, Real.cos_sq']
      ring
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at this
      exact this
    rw [hcos, hsin]
    have hpy := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (Real.cos (θ / 2))]
  have h2 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have h3 : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
    have : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith
  nlinarith [norm_nonneg (Complex.exp (θ * Complex.I) - 1), abs_nonneg θ, sq_abs θ]

theorem OMA.solution : type_of% @OMA.S_mo_339798.main := by
  refine ⟨fun z => 1 / (1 - z) ^ 2, ?_, ?_⟩
  · intro z hz
    have hnz : 1 - z ≠ 0 := by
      intro h
      have hz1 : z = 1 := (sub_eq_zero.mp h).symm
      rw [Metric.mem_ball, dist_zero_right, hz1, norm_one] at hz
      exact lt_irrefl 1 hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => 1 / (1 - w) ^ 2) z :=
      (differentiableAt_const 1).div (((differentiableAt_const 1).sub differentiableAt_id).pow 2)
        (pow_ne_zero 2 hnz)
    exact hd.differentiableWithinAt
  · refine Filter.tendsto_atTop_mono' _ (f₁ := fun r : ℝ => (32 * Real.pi * (1 - r) ^ 2)⁻¹) ?_ ?_
    · have h0 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < r :=
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
      have h1 : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 :=
        self_mem_nhdsWithin
      filter_upwards [h0, h1] with r hr0 hr1
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      let a : ℝ := (1 - r) / (2 * Real.pi)
      have ha0 : 0 < a := div_pos h1r (by positivity)
      have ha1 : a < 1 := by
        dsimp [a]
        rw [div_lt_one (by positivity)]
        linarith [Real.two_le_pi]
      let g : ℝ → ℝ := fun t =>
        ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2
      have hnz : ∀ t : ℝ, 1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) ≠ 0 := by
        intro t h
        have hz1 : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) = 1 :=
          (sub_eq_zero.mp h).symm
        have hnorm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ = r := by
          have hexp : (2 : ℂ) * Real.pi * t * Complex.I = ↑(2 * Real.pi * t) * Complex.I := by
            push_cast; ring
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hexp,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hz1, norm_one] at hnorm
        linarith
      have hg : Continuous g := by
        refine Continuous.pow (Continuous.norm ?_) 2
        refine continuous_const.div (Continuous.pow ?_ 2) (fun t => pow_ne_zero 2 (hnz t))
        refine continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp ?_))
        fun_prop
      have hint0a : IntervalIntegrable g MeasureTheory.volume 0 a := hg.intervalIntegrable 0 a
      have hinta1 : IntervalIntegrable g MeasureTheory.volume a 1 := hg.intervalIntegrable a 1
      have hsplit : ∫ t in (0:ℝ)..1, g t = (∫ t in (0:ℝ)..a, g t) + ∫ t in a..1, g t :=
        (intervalIntegral.integral_add_adjacent_intervals hint0a hinta1).symm
      have hnonneg : 0 ≤ ∫ t in a..1, g t :=
        intervalIntegral.integral_nonneg ha1.le (fun t _ => sq_nonneg _)
      have hle_int : ∫ t in (0:ℝ)..a, g t ≤ ∫ t in (0:ℝ)..1, g t := by
        linarith [hsplit, hnonneg]
      have hbound : ∀ t ∈ Set.Icc 0 a, (16 * (1 - r) ^ 4)⁻¹ ≤ g t := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hta : t ≤ (1 - r) / (2 * Real.pi) := ht.2
        have hθ0 : 0 ≤ 2 * Real.pi * t := by positivity
        have hθ1 : 2 * Real.pi * t ≤ 1 - r := by
          calc 2 * Real.pi * t ≤ 2 * Real.pi * ((1 - r) / (2 * Real.pi)) :=
                mul_le_mul_of_nonneg_left hta (by positivity)
            _ = 1 - r := mul_div_cancel₀ (1 - r) (by positivity)
        have hexp_eq : (2 : ℂ) * Real.pi * t * Complex.I = ↑(2 * Real.pi * t) * Complex.I := by
          push_cast; ring
        have hnorm_sub : ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ≤ 2 * (1 - r) := by
          have hdecomp : 1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) =
              ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - Complex.exp (↑(2 * Real.pi * t) * Complex.I)) := by
            rw [← hexp_eq]; push_cast; ring
          rw [hdecomp]
          calc ‖((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - Complex.exp (↑(2 * Real.pi * t) * Complex.I))‖
              ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (1 - Complex.exp (↑(2 * Real.pi * t) * Complex.I))‖ :=
                norm_add_le _ _
            _ = (1 - r) + r * ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg h1r.le, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg hr0.le, norm_sub_rev]
            _ ≤ (1 - r) + r * |2 * Real.pi * t| := by
                gcongr
                exact norm_exp_mul_I_sub_one_le (2 * Real.pi * t)
            _ = (1 - r) + r * (2 * Real.pi * t) := by
                rw [abs_of_nonneg hθ0]
            _ ≤ (1 - r) + 1 * (1 - r) := by
                gcongr
            _ = 2 * (1 - r) := by ring
        have hnorm_pos : 0 < ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ :=
          norm_pos_iff.mpr (hnz t)
        have hpow4 : ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4 ≤ 16 * (1 - r) ^ 4 := by
          calc ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4
              ≤ (2 * (1 - r)) ^ 4 := pow_le_pow_left₀ hnorm_pos.le hnorm_sub 4
            _ = 16 * (1 - r) ^ 4 := by ring
        have hg_eq : g t = (‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4)⁻¹ := by
          dsimp [g]
          rw [norm_div, norm_one, norm_pow, one_div, inv_pow, ← inv_pow]
          ring
        rw [hg_eq]
        exact inv_anti₀ (pow_pos hnorm_pos 4) hpow4
      have hint_const : (a - 0) * (16 * (1 - r) ^ 4)⁻¹ ≤ ∫ t in (0:ℝ)..a, g t := by
        calc (a - 0) * (16 * (1 - r) ^ 4)⁻¹
            = ∫ _ in (0:ℝ)..a, (16 * (1 - r) ^ 4)⁻¹ := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ t in (0:ℝ)..a, g t :=
              intervalIntegral.integral_mono_on ha0.le intervalIntegrable_const hint0a hbound
      have halg : (32 * Real.pi * (1 - r) ^ 2)⁻¹ = (1 - r) * ((a - 0) * (16 * (1 - r) ^ 4)⁻¹) := by
        dsimp [a]
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        have h1r0 : 1 - r ≠ 0 := h1r.ne'
        field_simp
        ring
      rw [halg]
      exact mul_le_mul_of_nonneg_left (hint_const.trans hle_int) h1r.le
    · rw [Filter.tendsto_atTop]
      intro b
      let M : ℝ := max b 1
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
      let δ : ℝ := (Real.sqrt (32 * Real.pi * M))⁻¹
      have hδ : 0 < δ := by positivity
      have hlo : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 1 - δ < r :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self 1 hδ))
      have hhi : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), r < 1 :=
        self_mem_nhdsWithin
      filter_upwards [hlo, hhi] with r hr_lo hr_hi
      have h1r : 0 < 1 - r := sub_pos.mpr hr_hi
      have h1r_lt : 1 - r < δ := by linarith
      have hsq : (1 - r) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ h1r_lt h1r.le two_ne_zero
      have hδsq : δ ^ 2 = (32 * Real.pi * M)⁻¹ := by
        dsimp [δ]
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      rw [hδsq] at hsq
      have hmul : 32 * Real.pi * (1 - r) ^ 2 < M⁻¹ := by
        calc 32 * Real.pi * (1 - r) ^ 2 < 32 * Real.pi * (32 * Real.pi * M)⁻¹ :=
              mul_lt_mul_of_pos_left hsq (by positivity)
          _ = M⁻¹ := by
              have hpi : (32 : ℝ) * Real.pi ≠ 0 := by positivity
              field_simp
      have hinv : M < (32 * Real.pi * (1 - r) ^ 2)⁻¹ := by
        rw [← inv_inv M]
        exact inv_strictAnti₀ (by positivity) hmul
      exact (le_max_left b 1).trans hinv.le
