import OMAStatements.S_mo_272930

theorem OMA.solution : type_of% @OMA.S_mo_272930.main := by
  intro G _ _ _ μ _ f hf hcompact p
  exact hf.memLp_of_hasCompactSupport hcompact
