import OMAStatements.S_mo_353374

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  intro X _ a b
  exact ⟨inf_le_left, le_sup_left, sup_eq_left.mpr inf_le_left⟩
