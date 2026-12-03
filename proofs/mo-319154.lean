import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hdenom : 0 < C * A + 1 := by positivity
  let e := Real.sqrt (B / (C * A + 1))
  have hquot : 0 < B / (C * A + 1) := div_pos hB hdenom
  have he : 0 < e := Real.sqrt_pos.2 hquot
  have he_sq : e ^ 2 = B / (C * A + 1) := Real.sq_sqrt hquot.le
  have hsmall : C * A * e ^ 2 < B := by
    calc
      C * A * e ^ 2 < (C * A + 1) * e ^ 2 :=
        mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos he 2)
      _ = B := by rw [he_sq, mul_div_cancel₀ B hdenom.ne']
  refine ⟨e, he, ?_⟩
  calc
    C * A * e ^ 4 = (C * A * e ^ 2) * e ^ 2 := by ring
    _ < B * e ^ 2 := mul_lt_mul_of_pos_right hsmall (pow_pos he 2)
