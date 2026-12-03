import OMAStatements.S_mo_466305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    have eq3 : x₁ * y₁ * y₂ + x₂ * z₁ * z₂ = w₁ * w₂ := by
      linear_combination h0
    have eq1 : x₁ + x₂ = 1 := by
      have h2 : (2 : ℂ) * (x₁ + x₂) = 2 * 1 := by
        linear_combination h1 + hm1 - 2 * h0
      exact mul_left_cancel₀ (by norm_num) h2
    have eq2 : x₁ * (y₁ + y₂) + x₂ * (z₁ + z₂) = w₁ + w₂ := by
      have h2 : (2 : ℂ) * (x₁ * (y₁ + y₂) + x₂ * (z₁ + z₂)) = 2 * (w₁ + w₂) := by
        linear_combination hm1 - h1
      exact mul_left_cancel₀ (by norm_num) h2
    exact ⟨eq1, eq2, eq3⟩
  · rintro ⟨eq1, eq2, eq3⟩ t
    linear_combination t ^ 2 * eq1 - t * eq2 + eq3
