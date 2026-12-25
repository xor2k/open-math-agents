import OMAStatements.S_mo_461201
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461201.main := by
  intro n A a b hA ha hb
  constructor
  · rintro ⟨P, hP, h⟩
    have h2 := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₂₁, mul_comm] at h2
    have h3 := mul_right_cancel₀ hP h2
    have h4 := mul_right_cancel₀ hA h3
    simpa using h4
  · rintro rfl
    exact ⟨1, by simp, by simp⟩
