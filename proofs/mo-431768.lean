import OMAStatements.S_mo_431768

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hxy : ⟪x i, y j⟫_ℝ ≤ 1 := by
      calc
        ⟪x i, y j⟫_ℝ ≤ ‖x i‖ * ‖y j‖ := real_inner_le_norm (x i) (y j)
        _ = 1 := by rw [hx i, hy j, mul_one]
    exact mul_le_of_le_one_right (hM i j) hxy
  · intro u hu
    simp [hu]
  · simp
