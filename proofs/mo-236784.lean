import OMAStatements.S_mo_236784

theorem OMA.solution : type_of% @OMA.S_mo_236784.main := by
  intro A _ d i θ h
  dsimp only
  intro x
  rw [map_add, h x, neg_mul]
  abel
