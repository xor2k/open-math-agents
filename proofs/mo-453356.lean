import OMAStatements.S_mo_453356
import Mathlib

open OMA.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  cases h with
  | inl ha =>
    refine ⟨0, a⁻¹, ?_⟩
    rw [mul_zero, sub_zero]
    simp [ha]
  | inr hb =>
    refine ⟨-b⁻¹, 0, ?_⟩
    rw [mul_zero, zero_sub, mul_neg, neg_neg]
    simp [hb]
