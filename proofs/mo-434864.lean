import OMAStatements.S_mo_434864

theorem OMA.solution : type_of% @OMA.S_mo_434864.main := by
  intro N _ χ _ hχ
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
