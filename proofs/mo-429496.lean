import OMAStatements.S_mo_429496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    constructor <;> cases abs_cases x <;> cases abs_cases (x-1) <;> linarith
  · rintro ⟨h0, h1⟩ z
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    cases abs_cases z <;> cases abs_cases (z-1) <;> linarith
