import OMAStatements.S_mo_3699

open OMA.S_mo_3699

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · apply (le_div_iff₀ hθ).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hθ)]
    nlinarith only [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ,
      sq_nonneg (Real.cos φ - Real.cos θ),
      sq_nonneg (Real.sin φ - Real.sin θ)]
  · intro hφ
    apply (eq_div_iff (ne_of_gt hφ)).2
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hφ)]
    nlinarith only [Real.sin_sq_add_cos_sq φ]
