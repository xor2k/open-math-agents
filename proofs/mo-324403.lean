import OMAStatements.S_mo_324403

theorem OMA.solution : type_of% @OMA.S_mo_324403.main := by
  intro E _ _ _ x hx
  have hne : (Metric.sphere (0 : E) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(‖v‖⁻¹) • v, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨y, hy⟩ := hne
      refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
      rw [norm_zero, sub_zero, dist_comm]
      exact Metric.mem_sphere.mp hy
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hy_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm.ne']
      refine (Metric.infDist_le_dist_of_mem hy_mem).trans_eq ?_
      have hle : 0 ≤ ‖x‖⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hnorm).mpr hx.le)
      calc
        dist x (‖x‖⁻¹ • x) = ‖(‖x‖⁻¹ - 1) • x‖ := by
          rw [dist_comm, dist_eq_norm, sub_smul, one_smul]
        _ = (‖x‖⁻¹ - 1) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hle]
        _ = 1 - ‖x‖ := by
          rw [sub_mul, inv_mul_cancel₀ hnorm.ne', one_mul]
  · refine (Metric.le_infDist hne).mpr fun y hy => ?_
    have hy1 : ‖y‖ = 1 := by simpa using hy
    have htri : ‖y‖ ≤ ‖x‖ + dist x y := by
      rw [dist_eq_norm]
      calc
        ‖y‖ = ‖x + (y - x)‖ := by simp
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le x (y - x)
        _ = ‖x‖ + ‖x - y‖ := by rw [norm_sub_rev]
    linarith
