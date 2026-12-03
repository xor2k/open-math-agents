import OMAStatements.S_mo_231561

/-- In any field of characteristic ≠ 2, -3 is a square if and only if X² + X + 1 has a root. -/
theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp [h2]
    linear_combination hu
  · rintro ⟨v, hv⟩
    refine ⟨2 * v + 1, ?_⟩
    linear_combination 4 * hv
