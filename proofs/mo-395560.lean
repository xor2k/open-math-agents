import OMAStatements.S_mo_395560

theorem OMA.solution : type_of% @OMA.S_mo_395560.main := by
  rintro ⟨nabla, h⟩
  have h1 := h Polynomial.X 1
  simp at h1
