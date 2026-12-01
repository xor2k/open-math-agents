import OMAStatements.S_mo_458178

theorem OMA.solution : type_of% @OMA.S_mo_458178.main := by
  intro _ _ U h
  obtain ⟨e⟩ := h
  exact U.botElim₁ (e U.topIntro₀)
