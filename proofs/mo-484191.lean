import OMAStatements.S_mo_484191
import Mathlib

namespace OMA_Helpers

theorem classify (f : (ℂ × ℂ) →ₗ[ℂ] ℂ) (hf : OMA.S_mo_484191.Mult f) :
    (∀ x, f x = 0) ∨ (∀ x, f x = x.1) ∨ (∀ x, f x = x.2) := by
  have key : ∀ x : ℂ × ℂ, f x = x.1 * f (1, 0) + x.2 * f (0, 1) := by
    intro x
    have hx : x = x.1 • ((1, 0) : ℂ × ℂ) + x.2 • ((0, 1) : ℂ × ℂ) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have ha : f (1, 0) = f (1, 0) * f (1, 0) := by
    rw [← hf]; simp
  have hb : f (0, 1) = f (0, 1) * f (0, 1) := by
    rw [← hf]; simp
  have hab : f (1, 0) * f (0, 1) = 0 := by
    rw [← hf]
    have h0 : ((1, 0) : ℂ × ℂ) * (0, 1) = 0 := by ext <;> simp
    rw [h0, map_zero]
  rcases mul_eq_zero.mp hab with h | h
  · by_cases h1 : f (0, 1) = 0
    · left; intro x; rw [key, h, h1]; ring
    · right; right; intro x
      have h2 : f (0, 1) = 1 := mul_left_cancel₀ h1 (by rw [← hb, mul_one])
      rw [key, h, h2]; ring
  · by_cases h1 : f (1, 0) = 0
    · left; intro x; rw [key, h, h1]; ring
    · right; left; intro x
      have h2 : f (1, 0) = 1 := mul_left_cancel₀ h1 (by rw [← ha, mul_one])
      rw [key, h, h2]; ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_484191.main := by
  refine ⟨OMA_Helpers.classify, ?_⟩
  rintro ⟨s, t, r, p, q, hr, hp, hq, h1, h2, h3, h4, h5, h6⟩
  have h1 := h1 1
  have h2 := h2 1
  have h3 := h3 1
  have h4 := h4 1
  have h5 := h5 1
  have h6 := h6 1
  rcases OMA_Helpers.classify r hr with h | h | h <;>
  rcases OMA_Helpers.classify p hp with h' | h' | h' <;>
  rcases OMA_Helpers.classify q hq with h'' | h'' | h'' <;>
  rw [h] at h1 h2 <;> rw [h'] at h3 h4 <;> rw [h''] at h5 h6 <;>
  first
  | exact zero_ne_one h1
  | exact zero_ne_one h3
  | exact zero_ne_one h6
  | exact one_ne_zero (h2.symm.trans h4)
  | exact one_ne_zero (h1.symm.trans h5)
  | exact one_ne_zero (h3.symm.trans h5)
