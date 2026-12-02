import OMAStatements.S_mo_393270

theorem OMA.solution : type_of% @OMA.S_mo_393270.main := by
  intro s c
  simp only [zero_mul, zero_div, Real.sinh_zero, Real.sin_zero, mul_zero,
    MeasureTheory.integral_zero]
