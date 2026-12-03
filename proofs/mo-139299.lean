import OMAStatements.S_mo_139299

open OMA.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  let t : ℝ := Real.sqrt (1 / 2)
  have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨t, ?_, ?_⟩
  · linarith only [ht]
  · intro x y hxy
    nlinarith only [ht, hxy, sq_nonneg (x - y)]
