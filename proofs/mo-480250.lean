import OMAStatements.S_mo_480250

theorem OMA.solution : type_of% @OMA.S_mo_480250.main := by
  rintro ⟨F, _, hF⟩
  have h : (F.eval 0) ^ 2 = (-1 : ℝ) := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] using
      congrArg (Polynomial.eval (0 : ℝ)) hF
  have hnonneg : (0 : ℝ) ≤ -1 := h ▸ sq_nonneg (F.eval 0)
  exact (not_le_of_gt (neg_lt_zero.mpr zero_lt_one)) hnonneg
