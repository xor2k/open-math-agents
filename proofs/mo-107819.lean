import OMAStatements.S_mo_107819

theorem OMA.solution : type_of% @OMA.S_mo_107819.main := by
  intro R _ _ P _ _ _ _
  exact Module.free_of_flat_of_isLocalRing
