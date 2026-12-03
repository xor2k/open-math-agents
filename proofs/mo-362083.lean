import OMAStatements.S_mo_362083

open OMA.S_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have he : -(2 : ℝ) * (Real.exp (-Real.log 2) - 1) = 1 := by
    rw [h]
    norm_num
  refine ⟨h, congrArg Real.exp he, ?_⟩
  rw [he, ← Real.exp_add]
  exact ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))
