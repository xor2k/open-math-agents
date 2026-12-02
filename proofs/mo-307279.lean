import OMAStatements.S_mo_307279

theorem OMA.solution : type_of% @OMA.S_mo_307279.main := by
  intro G V _ _ _ _ _ ρ
  exact ⟨ρ.averageMap, ρ.isProj_averageMap.map_mem, ρ.isProj_averageMap.map_id⟩
