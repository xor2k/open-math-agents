import OMAStatements.S_mo_14189

theorem OMA.solution : type_of% @OMA.S_mo_14189.main := by
  intro f g₁ g₂ g₃ n₁ n₂ n₃ c₁ c₂ c₃ hc₁ hc₂ hc₃
  let scale : ℂ := c₁ ^ n₁ * c₂ ^ n₂ * c₃ ^ n₃
  have hscale : scale ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero n₁ hc₁) (pow_ne_zero n₂ hc₂)) (pow_ne_zero n₃ hc₃)
  have factor (s : ℂ) :
      f s * (c₁ * g₁ s) ^ n₁ * (c₂ * g₂ s) ^ n₂ * (c₃ * g₃ s) ^ n₃ =
        scale * (f s * (g₁ s) ^ n₁ * (g₂ s) ^ n₂ * (g₃ s) ^ n₃) := by
    rw [mul_pow, mul_pow, mul_pow]
    dsimp only [scale]
    ac_rfl
  simp only [factor, mul_right_inj' hscale]
