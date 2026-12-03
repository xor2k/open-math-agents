import OMAStatements.S_mo_350703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h10 : a * c = 0 := by
    have := h 1 0
    simpa using this
  have h01 : b * d = 0 := by
    have := h 0 1
    simpa using this
  have h11 : (a + b) * (c + d) = 1 := by
    have := h 1 1
    simpa using this
  rcases mul_eq_zero.mp h10 with ha | hc <;> rcases mul_eq_zero.mp h01 with hb | hd
  · simp [ha, hb] at h11
  · right
    refine ⟨ha, hd, ?_⟩
    simpa [ha, hd] using h11
  · left
    refine ⟨hb, hc, ?_⟩
    simpa [hb, hc] using h11
  · simp [hc, hd] at h11
