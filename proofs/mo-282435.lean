import OMAStatements.S_mo_282435

open OMA.S_mo_282435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282435.main) := by
  intro h
  obtain ⟨f, hf, hne, hGauge⟩ := h 0 (1 / 2)
  have hOne : ∀ w, f (w + 1) = f w := by
    intro w
    simpa [mult] using hGauge false w
  have hArg : -(2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) =
      -((Real.pi : ℂ) * Complex.I) := by ring
  have hExp : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (1 / 2))) = -1 := by
    rw [hArg, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have hI : ∀ w, f (w + Complex.I) = -f w := by
    intro w
    have hw := hGauge true w
    rw [show mult true (1 / 2) w = -1 from hExp] at hw
    simpa [mult] using hw
  have hNormOne : Function.Periodic (fun w => ‖f w‖) 1 := fun w => by simp only [hOne]
  have hNormI : Function.Periodic (fun w => ‖f w‖) Complex.I := fun w => by
    simp only [hI, norm_neg]
  -- Integer translates of the unit square cover the plane and preserve the norm.
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 2).image hf.continuous).isBounded.exists_norm_le
  have hBounded : Bornology.IsBounded (Set.range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    let v := w - (⌊w.re⌋ • (1 : ℂ) + ⌊w.im⌋ • Complex.I)
    have hvNorm : ‖f v‖ = ‖f w‖ :=
      ((hNormOne.zsmul ⌊w.re⌋).add_period (hNormI.zsmul ⌊w.im⌋)).sub_eq w
    have hvRe : v.re = Int.fract w.re := by
      simp [v, zsmul_eq_mul, Complex.mul_re]
    have hvIm : v.im = Int.fract w.im := by
      simp [v, zsmul_eq_mul, Complex.mul_im]
    have hv : v ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖v‖ ≤ |v.re| + |v.im| := Complex.norm_le_abs_re_add_abs_im v
        _ ≤ 2 := by
          rw [hvRe, hvIm, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
          linarith [Int.fract_lt_one w.re, Int.fract_lt_one w.im]
    rw [← hvNorm]
    exact hC (f v) ⟨v, hv, rfl⟩
  have hConst : f (0 + Complex.I) = f 0 := hf.apply_eq_apply_of_bounded hBounded _ _
  rw [hI] at hConst
  exact hne 0 (by linear_combination -hConst / 2)
