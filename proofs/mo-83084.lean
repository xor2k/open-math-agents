import OMAStatements.S_mo_83084

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc hbc
  have hsq : (Real.sqrt a * Real.sqrt c) ^ 2 = a * c := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]
  have hac : 0 < a * c := mul_pos ha hc
  have hdiv : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [div_pow, hsq, div_le_one hac]
    exact hbc
  refine ⟨?_, sub_nonneg.mpr hdiv⟩
  nlinarith [sq_abs (b / (Real.sqrt a * Real.sqrt c)), abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]
