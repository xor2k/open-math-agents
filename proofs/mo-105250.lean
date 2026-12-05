import OMAStatements.S_mo_105250

theorem OMA.solution : type_of% @OMA.S_mo_105250.main := by
  intro R _ _ _ _ F G _ _ _ _ k
  dsimp only
  rw [← Ideal.map_pow, ← Ideal.mem_comap, Ideal.comap_map_quotientMk]
