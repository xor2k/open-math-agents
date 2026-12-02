import OMAStatements.S_mo_416694

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hcont, hzero, hone, hinj⟩
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hstart : H 0 0 ≤ H 0 1 := by
    simp [hzero]
  have hend : H 1 1 ≤ H 1 0 := by
    simp [hone]
  obtain ⟨t, ht, heq⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.mpr h01) (Set.right_mem_Icc.mpr h01)
    (hcont 0) (hcont 1) hstart hend
  exact (by decide : (0 : Fin 2) ≠ 1) (hinj t ht heq)
