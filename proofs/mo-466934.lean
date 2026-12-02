import OMAStatements.S_mo_466934

-- adapted from `U_eq_double_integral` in mo-473556.lean
private lemma scaled_trig_sq (a t : ℝ) :
    (a * Real.cos t)^2 + (a * Real.sin t)^2 = a^2 := by
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [scaled_trig_sq, Real.cos_sq_add_sin_sq]
  · simpa only [neg_mul, neg_sq, add_comm] using scaled_trig_sq (Real.cos r) s
  · simp only [neg_mul, neg_sq, scaled_trig_sq, Real.sin_sq_add_cos_sq]
  · ring
  · refine ⟨?_, (Real.hasDerivAt_sin s).const_mul (Real.cos r),
      (Real.hasDerivAt_cos r).mul_const (Real.cos s),
      (Real.hasDerivAt_cos r).mul_const (Real.sin s), Real.hasDerivAt_sin r⟩
    simpa only [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
