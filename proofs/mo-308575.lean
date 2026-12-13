import OMAStatements.S_mo_308575

theorem OMA.solution : type_of% @OMA.S_mo_308575.main := by
  intro G _
  refine ⟨Subgroup.top_lowerCentralSeries_one, derivedSeries_one G, ?_, ?_, ?_⟩
  · change (⁅(⊤ : Subgroup G), ⊤⁆ : Subgroup G).Characteristic
    infer_instance
  · intro x y
    exact mul_comm (G := Abelianization G) x y
  · exact ⟨MulEquiv.refl (Abelianization G)⟩
