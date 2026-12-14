import OMAStatements.S_mo_434583

theorem OMA.solution : type_of% @OMA.S_mo_434583.main := by
  intro N _ χ hχ
  exact χ.LFunction_ne_zero_of_re_eq_one Complex.one_re (.inl hχ)
