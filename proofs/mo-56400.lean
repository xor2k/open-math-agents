import OMAStatements.S_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, ?_, ?_⟩
  · simp
  · have hL : 0 < C + 1 := by linarith
    have hsqrt : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hL
    have hdiv : C / (C + 1) < 1 := (div_lt_one hL).mpr (by linarith)
    calc (C / (C + 1)) * Real.sqrt (C + 1)
        < 1 * Real.sqrt (C + 1) := mul_lt_mul_of_pos_right hdiv hsqrt
      _ = Real.sqrt (C + 1) := one_mul _
