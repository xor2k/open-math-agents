import OMAStatements.S_mo_79332

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro k
    have hcont : Continuous (fun h : ℝ => (Real.sinc ((k : ℝ) * h) : ℂ) * x k) :=
      (Complex.continuous_ofReal.comp (Real.continuous_sinc.comp (continuous_const.mul continuous_id))).mul
        continuous_const
    simpa [Real.sinc_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine Filter.Eventually.of_forall fun h k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |Real.sinc ((k : ℝ) * h)| * ‖x k‖ ≤ 1 * ‖x k‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one _) (norm_nonneg _)
      _ = ‖x k‖ := one_mul _
