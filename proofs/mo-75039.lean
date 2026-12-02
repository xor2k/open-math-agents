import OMAStatements.S_mo_75039

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  constructor
  · intro i k hiLower hiUpper hkLower hkUpper hInv
    interval_cases i <;> interval_cases k <;> norm_num at hInv <;> norm_num
  · exact ⟨4, 5, by decide⟩
