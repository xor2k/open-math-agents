import OMAStatements.S_mo_426791

theorem OMA.solution : type_of% @OMA.S_mo_426791.main := by
  intro E _ _ _ f tmin tmax t₀ x₀ a L K h
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
