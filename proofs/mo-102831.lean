import OMAStatements.S_mo_102831

open Matrix OMA.S_mo_102831

theorem OMA.solution : type_of% @OMA.S_mo_102831.main := by
  intro R _ d g g₁ g₂ S M U
  refine ⟨?_, ?_, ?_, ?_, isSymm_mul_transpose_self M, ?_, ?_⟩
  · intro h
    unfold IsSymm at h ⊢
    simp only [congAct, transpose_mul, transpose_transpose, h, mul_assoc]
  · simp [congAct]
  · simp [congAct, transpose_mul, mul_assoc]
  · rw [congAct, det_mul, det_mul, det_transpose, sq, mul_right_comm]
  · simp only [congAct, transpose_mul, mul_assoc]
  · intro h
    rw [transpose_mul, mul_assoc, ← mul_assoc U, h, one_mul]
