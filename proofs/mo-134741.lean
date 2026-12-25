import OMAStatements.S_mo_134741

open OMA.S_mo_134741

theorem OMA.solution : type_of% @OMA.S_mo_134741.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l ⟨h1, _, h3, _⟩
    exact ⟨⟨by omega, by omega⟩, h1⟩
  · intro l ⟨hw, _⟩
    exact hw
  · refine ⟨(1, 0), ?_, ?_⟩
    · simp [isNondegenLDS, isWeaklyDom]
    · simp [isDiscreteSeries]
  · refine ⟨(0, 0), ?_, ?_⟩
    · simp [isWeaklyDom]
    · simp [isNondegenLDS]
  · intro l ⟨⟨h1, h2⟩, h3⟩
    constructor
    · simp only [minimalKType]
      omega
    · simp [minimalKType]
  · intro l
    simp only [isNondegenLDS, isWeaklyDom, isDiscreteSeries]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hz : l.2 = 0
      · right; exact ⟨by omega, hz⟩
      · left; exact ⟨h3, by omega, by omega, by omega⟩
    · rintro (⟨h1, _, h3, _⟩ | ⟨h1, hz⟩)
      · exact ⟨⟨by omega, by omega⟩, h1⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
