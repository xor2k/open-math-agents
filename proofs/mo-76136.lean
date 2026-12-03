import OMAStatements.S_mo_76136

theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  simpa using fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (ω : ℂ)
