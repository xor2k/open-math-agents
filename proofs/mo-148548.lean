import OMAStatements.S_mo_148548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a hd hs ha0 hR
  set p := FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a) with hp
  have hrad : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    set s : NNReal := NNReal.sqrt r
    have hs1 : (s : ENNReal) < FormalMultilinearSeries.radius (FormalMultilinearSeries.ofScalars ℂ a) := by
      refine lt_of_lt_of_le ?_ hR
      have : s < 1 := by
        simpa [s] using NNReal.sqrt_lt_sqrt.2 (show r < 1 by exact_mod_cast hr)
      exact_mod_cast this
    obtain ⟨C, hC0, hC⟩ := FormalMultilinearSeries.norm_mul_pow_le_of_lt_radius _ hs1
    have hC' : ∀ n, ‖a n‖ * (s:ℝ) ^ n ≤ C := fun n => by
      have := hC n
      rwa [FormalMultilinearSeries.ofScalars_norm_eq_mul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one] at this
    have hs0 : (0:ℝ) ≤ s := s.2
    have hs1' : (s:ℝ) ≤ 1 := by
      have : s < 1 := by simpa [s] using NNReal.sqrt_lt_sqrt.2 (show r < 1 by exact_mod_cast hr)
      exact_mod_cast this.le
    have hrs : (r:ℝ) = (s:ℝ)^2 := by simp [s]
    refine p.le_radius_of_bound (scale ^ d * C * C) fun k => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm_eq_mul, ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
    unfold OMA.S_mo_148548.lagged
    split_ifs with hk
    · rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, hrs]
      have h1 := hC' k
      have h2 := hC' (k - d)
      have e : ((s:ℝ)^2)^k = (s:ℝ)^k * ((s:ℝ)^(k-d) * (s:ℝ)^d) := by
        rw [← pow_add, Nat.sub_add_cancel hk.le, ← pow_mul, ← pow_add]; ring_nf
      rw [e]
      have hsd : (s:ℝ)^d ≤ 1 := pow_le_one₀ hs0 hs1'
      have : ‖a k‖ * ‖a (k-d)‖ * ((s:ℝ)^k * ((s:ℝ)^(k-d) * (s:ℝ)^d)) ≤ C * C :=
        calc _ = (‖a k‖ * (s:ℝ)^k) * ((‖a (k-d)‖ * (s:ℝ)^(k-d)) * (s:ℝ)^d) := by ring
          _ ≤ C * (C * 1) := by
            gcongr
          _ = C * C := by ring
      have hsc : 0 ≤ scale ^ d := pow_nonneg hs.le _
      calc scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((s:ℝ)^k * ((s:ℝ)^(k-d) * (s:ℝ)^d))
          = scale ^ d * (‖a k‖ * ‖a (k-d)‖ * ((s:ℝ)^k * ((s:ℝ)^(k-d) * (s:ℝ)^d))) := by ring
        _ ≤ scale ^ d * (C * C) := mul_le_mul_of_nonneg_left this hsc
        _ = _ := by ring
    · simp; positivity
  refine ⟨hrad, ?_⟩
  have hb := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  have han := hb.analyticOnNhd
  intro z hz
  have : FormalMultilinearSeries.ofScalarsSum (E := ℂ) (OMA.S_mo_148548.lagged d scale a) = p.sum := by
    funext x; rfl
  rw [this]
  exact han z (Metric.eball_subset_eball hrad hz)
