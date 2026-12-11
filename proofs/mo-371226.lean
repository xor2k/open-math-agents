import OMAStatements.S_mo_371226

open MeasureTheory Set

namespace OMA.LaplaceProof

private theorem scaledIntegral (α d : ℝ) (hα : -1 < α) (hd : 0 < d) :
    (∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-d * t)) =
      (1 / d) ^ (α + 1) * Real.Gamma (α + 1) := by
  simpa only [Real.rpow_one, div_one, mul_one, one_div, Real.rpow_neg_eq_inv_rpow] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := 1) zero_lt_one hα hd)

private theorem exp_mul_power (a α b t : ℝ) :
    Real.exp (-a * t) * (t ^ α * Real.exp (b * t)) =
      t ^ α * Real.exp (-(a - b) * t) := by
  calc
    _ = t ^ α * (Real.exp (-a * t) * Real.exp (b * t)) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -a * t + b * t = -(a - b) * t by ring]

end OMA.LaplaceProof

open OMA.S_mo_371226 OMA.LaplaceProof

theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  constructor
  · intro f hf C α b _ hα h z hz
    have hd : 0 < z.re - b := sub_pos.mpr hz
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * f t
    let M : ℝ → ℝ := fun t ↦ C * (t ^ α * Real.exp (-(z.re - b) * t))
    have hbase : Integrable (fun t ↦ t ^ α * Real.exp (-(z.re - b) * t)) μ := by
      simpa only [μ, IntegrableOn, Real.rpow_one] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hα zero_lt_one hd)
    have hM : Integrable M μ := hbase.const_mul C
    have hg_meas : Measurable g :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul hf
    have hle : (fun t ↦ ‖g t‖) ≤ᵐ[μ] M := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      change ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤ C * (t ^ α * Real.exp (-(z.re - b) * t))
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.neg_re]
      calc
        _ ≤ Real.exp (-z.re * t) * (C * (t ^ α * Real.exp (b * t))) :=
          mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le
        _ = _ := by
          rw [← exp_mul_power z.re α b t]
          ring
    have hg : Integrable g μ := hM.mono' hg_meas.aestronglyMeasurable hle
    change ‖∫ t, g t ∂μ‖ ≤ _
    calc
      _ ≤ ∫ t, ‖g t‖ ∂μ := norm_integral_le_integral_norm g
      _ ≤ ∫ t, M t ∂μ := integral_mono_ae hg.norm hM hle
      _ = _ := by
        change (∫ t in Ioi (0 : ℝ), C * (t ^ α * Real.exp (-(z.re - b) * t))) = _
        rw [integral_const_mul, scaledIntegral α (z.re - b) hα hd]
  · intro α b σ hα hb
    rw [laplace, ← scaledIntegral α (σ - b) hα (sub_pos.mpr hb),
      ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, exp_mul_power]
