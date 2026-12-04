import OMAStatements.S_mo_278779

open OMA.S_mo_278779

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  constructor
  · intro E _ _ x y a h
    exact h a
  · intro a ha
    have h₁ : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    have h₂ : (2 * a) * a⁻¹ = 2 := by
      rw [mul_assoc, h₁, mul_one]
    refine ⟨(2, 1), (0, a⁻¹), ?_, ?_⟩
    · change max ‖(2 : ℝ) - a * 0‖ ‖(1 : ℝ) - a * a⁻¹‖ =
        max ‖(2 : ℝ) + a * 0‖ ‖(1 : ℝ) + a * a⁻¹‖
      norm_num [h₁, Real.norm_eq_abs, max_def]
    · intro h
      have hbad := h (2 * a)
      change max ‖(2 : ℝ) - (2 * a) * 0‖ ‖(1 : ℝ) - (2 * a) * a⁻¹‖ =
        max ‖(2 : ℝ) + (2 * a) * 0‖ ‖(1 : ℝ) + (2 * a) * a⁻¹‖ at hbad
      norm_num [h₂, Real.norm_eq_abs, max_def] at hbad
