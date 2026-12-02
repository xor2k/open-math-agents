import OMAStatements.S_mo_459869

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v _ _ huv
    rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · simp [intervalIntegral.integral_div]
    norm_num
  · norm_num
