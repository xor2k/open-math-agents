import OMAStatements.S_mo_188

theorem OMA.solution : type_of% @OMA.S_mo_188.main := by
  intro R _ n A P
  simp [Matrix.det_mul, Matrix.det_transpose]
  ring
