import OMAStatements.S_mse_4265002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  have hq : q * t = i * q^(k+1) := by rw [← h₂]; ring
  have h4 : 2*(q-1)*n^2 = i*(q^(k+1)-1) := by rw [← h₃]; linear_combination (-(q-1)) * h₁
  constructor
  · linear_combination (-1 : ℚ) * hq + h4
  · rw [eq_div_iff (by positivity)]
    linear_combination (-i) * h₁ - 2 * h₂
