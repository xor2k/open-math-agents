import OMAStatements.S_mo_264464

theorem OMA.solution : type_of% @OMA.S_mo_264464.main := by
  intro N _ χ s hχs hs
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs
