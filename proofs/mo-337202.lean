import OMAStatements.S_mo_337202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have h_id : (-a ^ 2 + c ^ 2) * (-b ^ 2 + d ^ 2) =
      (-a * b + c * d) ^ 2 - (c * b - a * d) ^ 2 := by ring
  rw [h1, h2, h3] at h_id
  nlinarith [sq_nonneg (c * b - a * d)]
