import OMAStatements.S_mo_195840
import Mathlib

namespace OMA_Helpers

theorem chart_iff (x y z : ℤ) :
    OMA.S_mo_195840.chart x y z ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ x+z ∧ 0 ≤ y+z := by
  constructor
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨x - max 0 (-z), y - max 0 (-z), z + max 0 (-z), max 0 (-z), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_195840.main := by
  intro x y z
  refine ⟨OMA_Helpers.chart_iff x y z, ?_⟩
  intro n hn h
  rw [OMA_Helpers.chart_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [← mul_add] at h3 h4
  exact ⟨nonneg_of_mul_nonneg_right h1 hn, nonneg_of_mul_nonneg_right h2 hn,
    nonneg_of_mul_nonneg_right h3 hn, nonneg_of_mul_nonneg_right h4 hn⟩
