import OMAStatements.S_mo_316450

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, fun c hc => ?_⟩
  have hexp : Real.exp c ≤ 2 := by
    have hpos : 0 < Real.exp c := Real.exp_pos c
    have hmul := mul_le_mul_of_nonneg_right hc hpos.le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  rw [← Real.log_exp c]
  exact Real.log_le_log (Real.exp_pos c) hexp
