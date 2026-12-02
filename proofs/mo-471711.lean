import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx1 hy1 hx2 hy2 ha hb
  simp only
  generalize hu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁) = u
  generalize hv : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁) = v
  have hu' : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = y₂⁻¹ * z₂ - y₁⁻¹ * z₁ := by
    rw [← hu, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hv' : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v = x₂⁻¹ * z₂ - x₁⁻¹ * z₁ := by
    rw [← hv, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have h1 : y₁ * (y₁⁻¹ * z₁ - y₁⁻¹ * x₁ * u) = z₁ - x₁ * u := by
    rw [mul_sub, mul_inv_cancel_left₀ hy1, mul_assoc, mul_inv_cancel_left₀ hy1]
  have e : y₁⁻¹ * z₁ - y₁⁻¹ * x₁ * u = y₂⁻¹ * z₂ - y₂⁻¹ * x₂ * u := by
    rw [sub_mul] at hu'
    simp only [mul_assoc] at hu' ⊢
    rw [sub_eq_sub_iff_add_eq_add]
    rw [← sub_eq_zero] at hu' ⊢
    rw [← hu']; abel
  have h2 : y₂ * (y₁⁻¹ * z₁ - y₁⁻¹ * x₁ * u) = z₂ - x₂ * u := by
    rw [e, mul_sub, mul_inv_cancel_left₀ hy2, mul_assoc, mul_inv_cancel_left₀ hy2]
  have hv0 : y₁⁻¹ * z₁ - y₁⁻¹ * x₁ * u = v := by
    generalize y₁⁻¹ * z₁ - y₁⁻¹ * x₁ * u = w at h1 h2 ⊢
    refine mul_left_cancel₀ hb ?_
    rw [hv', sub_mul, mul_assoc, mul_assoc, h1, h2]
    simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ hx1, inv_mul_cancel₀ hx2, one_mul]
    abel
  have g1 : y₁ * v = z₁ - x₁ * u := by rw [← hv0]; exact h1
  have g2 : y₂ * v = z₂ - x₂ * u := by rw [← hv0]; exact h2
  constructor
  · rw [mul_neg, mul_neg, g1]; simp; abel
  · rw [mul_neg, mul_neg, g2]; simp; abel
