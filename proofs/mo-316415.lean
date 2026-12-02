import OMAStatements.S_mo_316415
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hdet h₁ h₂ h₃ _ _
  -- A weighted sum cancels the bilinear terms in the middle equations.
  have hlinear : a₂₁ * a₃₂ * x₂ + a₂₃ * a₃₁ * x₃ = 0 := by
    linear_combination a₃₂ * h₂ + a₂₃ * h₃
  have hprod : (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) * x₂ = 0 := by
    linear_combination (a₂₃ * a₃₁) * h₁ - a₁₃ * hlinear
  have hx₂ : x₂ = 0 := (mul_eq_zero_iff_left hdet).mp hprod
  exact ⟨hx₂, fun h => h.1 hx₂⟩
