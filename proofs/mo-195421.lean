import OMAStatements.S_mo_195421

theorem OMA.solution : type_of% @OMA.S_mo_195421.main := by
  intro R _ _ w a b c hw ha hb hc
  refine ⟨mul_ne_zero (pow_ne_zero 2 hw) (mul_ne_zero (mul_ne_zero ha hb) hc), ?_, ?_⟩
  · intro I h
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow h 2)
  · rintro I (⟨h1, h2, h3⟩ | ⟨h, h1 | h1 | h1⟩)
    · rw [show w ^ 2 * (a * b * c) = a * b * c * w ^ 2 by ring, pow_succ, pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3)
    · rw [show w ^ 2 * (a * b * c) = w * w * a * (b * c) by ring, pow_succ, pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.mul_mem_mul h h) h1)
    · rw [show w ^ 2 * (a * b * c) = w * w * b * (a * c) by ring, pow_succ, pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.mul_mem_mul h h) h1)
    · rw [show w ^ 2 * (a * b * c) = w * w * c * (a * b) by ring, pow_succ, pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (Ideal.mul_mem_mul h h) h1)
