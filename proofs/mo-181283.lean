import OMAStatements.S_mo_181283
import Mathlib

open OMA.S_mo_181283

theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet h
  obtain ⟨hT, hTx⟩ := h
  unfold T at hT
  unfold Tx at hTx
  have hx := Real.sin_sq_add_cos_sq x
  have h₁ : a * Real.cos y + b * Real.sin y = 0 := by
    linear_combination Real.cos x * hT - Real.sin x * hTx -
      (a * Real.cos y + b * Real.sin y) * hx
  have h₂ : c * Real.cos y + d * Real.sin y = 0 := by
    linear_combination Real.sin x * hT + Real.cos x * hTx -
      (c * Real.cos y + d * Real.sin y) * hx
  have hcos : (a * d - b * c) * Real.cos y = 0 := by
    linear_combination d * h₁ - b * h₂
  have hsin : (a * d - b * c) * Real.sin y = 0 := by
    linear_combination a * h₂ - c * h₁
  have hy := Real.sin_sq_add_cos_sq y
  rw [(mul_eq_zero.mp hsin).resolve_left hdet,
    (mul_eq_zero.mp hcos).resolve_left hdet] at hy
  norm_num at hy
