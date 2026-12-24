import OMAStatements.S_mo_232233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232233.main := by
  intro G _ a b c d e h1 h2 h3 hd he
  have hz : (a * b) ^ 3 = a ^ 2 * (b * a ^ 2 * b) := by
    calc (a * b) ^ 3 = a * (b * a * b) * (a * b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * (a * b * a) * (a * b) := by rw [h1]
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h6 : (a * b) ^ 6 = (a * b) ^ 3 * (a * b) ^ 3 := by rw [← pow_add]
  have hc : c * b * c⁻¹ = b⁻¹ * c * b := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq,
      ← mul_assoc, ← mul_assoc, h2]
  have he' : e = (b * a ^ 2 * b)⁻¹ * c * (b * a ^ 2 * b) := by
    calc e = b⁻¹ * (a ^ 2)⁻¹ * (c * b * c⁻¹) * a ^ 2 * b := by
          rw [he]; simp only [mul_assoc]
      _ = _ := by rw [hc]; simp only [mul_assoc, mul_inv_rev]
  have hac : a ^ 2 * c = c * a ^ 2 := (show Commute a c from h3).pow_left 2
  constructor
  · rw [hd, h6, he', hz]
    generalize b * a ^ 2 * b = w
    symm
    calc c⁻¹ * (a ^ 2 * w) * (w⁻¹ * c * w) * (a ^ 2 * w)
        = c⁻¹ * (a ^ 2 * c) * w * (a ^ 2 * w) := by group
      _ = _ := by rw [hac]; group
  · rw [hd, h6, hz, pow_two (a ^ 2 * b * a ^ 2 * b)]
    simp only [mul_assoc]
