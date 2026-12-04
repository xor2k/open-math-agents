import OMAStatements.S_mo_451015

open OMA.S_mo_451015

theorem OMA.solution : type_of% @OMA.S_mo_451015.main := by
  intro d x y hxy h
  obtain ⟨z, hz⟩ := h
  have nx : ‖x.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using x.property
  have ny : ‖y.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using y.property
  have nz : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using z.property
  rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at nz
  have nsum : ‖x.val + y.val‖ = 2 := by linarith
  have hpar :
      ‖x.val + y.val‖ ^ 2 + ‖x.val - y.val‖ ^ 2 =
        2 * (‖x.val‖ ^ 2 + ‖y.val‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right]
    ring
  rw [nsum, nx, ny] at hpar
  have hsq : ‖x.val - y.val‖ ^ 2 = 0 := by linarith
  have ndiff : ‖x.val - y.val‖ = 0 := by
    simpa only [pow_two, mul_eq_zero, or_self] using hsq
  exact hxy (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp ndiff)))
