import OMAStatements.S_mo_319952

/-- The annihilator congruent to one modulo the Jacobson radical is a unit. -/
theorem OMA.solution : type_of% @OMA.S_mo_319952.main := by
  intro R M _ _ _ I N hfg hmul hrad
  obtain ⟨r, hr, hann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I N hfg hmul
  have hunit : IsUnit r := Ideal.isUnit_of_sub_one_mem_jacobson_bot r (hrad hr)
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  exact hunit.smul_eq_zero.mp (hann x hx)
