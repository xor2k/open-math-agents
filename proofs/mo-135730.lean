import OMAStatements.S_mo_135730

open OMA.S_mo_135730

theorem OMA.solution : type_of% @OMA.S_mo_135730.main := by
  intro A B _ _ f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T S
    exact (Submonoid.map_le_iff_le_comap).symm
  · intro S₁ S₂
    ext x
    simp [Submonoid.mem_comap, Submonoid.mem_inf]
  · intro x hx
    exact Real.log_nonneg_iff hx
  · intro r x hx
    rw [Real.le_log_iff_exp_le hx, Real.log_le_iff_le_exp hx]
  · simp only [Real.log_one, add_zero]
    have hpos : (0 : ℝ) < Real.log (1 + 1 : ℝ) := Real.log_pos (by norm_num)
    linarith
