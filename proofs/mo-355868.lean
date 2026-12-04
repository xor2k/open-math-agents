import OMAStatements.S_mo_355868
open OMA.S_mo_355868

theorem OMA.solution : type_of% @OMA.S_mo_355868.main := by
  refine ⟨⟨3, by decide⟩, ⟨4, by decide⟩, ?_, ?_, ?_⟩
  · simp only [twoSegments, incident]
    decide
  · simp only [twoSegments, incident]
    decide
  · rintro ⟨ve, _, _⟩
    have hc : 3 = 4 := by
      simpa only [Fintype.card_fin] using Fintype.card_congr ve
    omega
