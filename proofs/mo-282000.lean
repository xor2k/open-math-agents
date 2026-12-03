import OMAStatements.S_mo_282000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      have hbc : b * c = 0 := by
        simpa using h.symm
      rcases mul_eq_zero.mp hbc with hb | hc
      · subst hb
        refine ⟨0, 1, c, d, ?_, ?_, ?_, ?_⟩ <;> ring
      · subst hc
        refine ⟨b, d, 0, 1, ?_, ?_, ?_, ?_⟩ <;> ring
    · refine ⟨1, c * a⁻¹, a, b, ?_, ?_, ?_, ?_⟩
      · ring
      · ring
      · field_simp [ha]
      · calc
          d = (a * d) * a⁻¹ := by field_simp [ha]
          _ = (b * c) * a⁻¹ := by rw [h]
          _ = c * a⁻¹ * b := by ring
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
