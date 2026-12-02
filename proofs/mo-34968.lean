import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y h
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 := by
        nlinarith only [h, sq_nonneg (‖x‖ - 1), sq_nonneg (‖y‖ - 1)]
  · exact ⟨1, -1, by norm_num [Real.norm_eq_abs], by norm_num [Real.norm_eq_abs]⟩
