import OMAStatements.S_mo_250304

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  have h_bessel : ∀ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2 ≤ 1 := by
    intro j
    have hnorm : ‖v j‖ ^ 2 = 1 := by
      rw [hv.1 j]
      norm_num
    have h0 : 0 ≤ ‖v j - ∑ i : Fin k, ⟪u i, v j⟫_ℝ • u i‖ ^ 2 := sq_nonneg _
    have h1 : ⟪v j, ∑ i : Fin k, ⟪u i, v j⟫_ℝ • u i⟫_ℝ = ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2 := by
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_smul_right, real_inner_comm, Real.norm_eq_abs, sq_abs, sq]
    have h2 : ‖∑ i : Fin k, ⟪u i, v j⟫_ℝ • u i‖ ^ 2 = ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_sum]
      simp_rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu]
      simp [Real.norm_eq_abs, sq]
    rw [norm_sub_sq_real, h1, h2, hnorm] at h0
    linarith
  calc
    ∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2
        ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun j _ => h_bessel j)
    _ = k := by simp
