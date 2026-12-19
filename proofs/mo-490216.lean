import OMAStatements.S_mo_490216

theorem OMA.solution : type_of% @OMA.S_mo_490216.main := by
  intro X _ s f hs hne hf
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne hf
  exact ⟨x, hx, fun _ hy => hmax hy⟩
