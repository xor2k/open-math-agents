import OMAStatements.S_mo_231469

open OMA.S_mo_231469

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, hs] <;> norm_num
  have hc (x : ℝ) : (h x) ^ 2 = 1 / 2 := by
    by_cases hx : x ≤ 1 / 2
    · simpa only [h, if_pos hx] using hv
    · simpa only [h, if_neg hx, neg_sq] using hv
  have hi : (∫ x in (0 : ℝ)..1, (h x) ^ 2) = 1 / 2 := by
    simp only [hc]
    norm_num [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨hi, ?_⟩
  rw [hi]
  norm_num
