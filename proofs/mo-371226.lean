import OMAStatements.S_mo_371226

open MeasureTheory Set OMA.S_mo_371226

namespace OMA

private theorem exp_mul_power (α b σ t : ℝ) :
    Real.exp (-(σ * t)) * (t ^ α * Real.exp (b * t)) =
      t ^ α * Real.exp (-((σ - b) * t)) := by
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem power_integral {α r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-(r * t))) =
      (1 / r) ^ (α + 1) * Real.Gamma (α + 1) := by
  simpa only [add_sub_cancel_right] using
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (by linarith) hr

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_371226.main := by
  constructor
  · intro f hf C α b _ hα hbound z hz
    have hgap : 0 < z.re - b := sub_pos.mpr hz
    have hpower : IntegrableOn
        (fun t : ℝ ↦ t ^ α * Real.exp (-((z.re - b) * t))) (Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hα one_pos hgap
    have hmajorant : IntegrableOn
        (fun t : ℝ ↦ C * (t ^ α * Real.exp (-((z.re - b) * t)))) (Ioi 0) :=
      hpower.const_mul C
    have hle (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        ‖Complex.exp (-z * (t : ℂ)) * f t‖ ≤
          C * (t ^ α * Real.exp (-((z.re - b) * t))) := by
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.neg_re, neg_mul]
      calc
        _ ≤ Real.exp (-(z.re * t)) * (C * (t ^ α * Real.exp (b * t))) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
        _ = _ := by rw [mul_left_comm, exp_mul_power]
    have hkernel : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) (Ioi 0) := by
      have hmeas : Measurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) := by
        fun_prop
      exact hmajorant.mono' hmeas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    calc
      ‖laplace f z‖ ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-z * (t : ℂ)) * f t‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), C * (t ^ α * Real.exp (-((z.re - b) * t))) :=
        setIntegral_mono_on hkernel.norm hmajorant measurableSet_Ioi hle
      _ = _ := by rw [integral_const_mul, power_integral hα hgap]
  · intro α b σ hα hσ
    unfold laplace
    calc
      _ = ∫ t in Ioi (0 : ℝ), (↑(t ^ α * Real.exp (-((σ - b) * t))) : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        dsimp only
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Complex.ofReal_mul, neg_mul, exp_mul_power]
      _ = _ := by rw [integral_complex_ofReal, power_integral hα (sub_pos.mpr hσ)]
