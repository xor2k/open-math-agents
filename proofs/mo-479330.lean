import OMAStatements.S_mo_479330

theorem OMA.solution : type_of% @OMA.S_mo_479330.main := by
  intro C _ D _ F G adj₁ adj₂ h
  have e := CategoryTheory.Adjunction.ext h
  exact ⟨congrArg CategoryTheory.Adjunction.counit e, e⟩
