import OMAStatements.S_mo_195532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532.main) := by
  intro h
  have hzero : (0 : ℤ) = 1 := by
    simpa only [LinearMap.zero_apply] using h 0 1
  exact zero_ne_one hzero
