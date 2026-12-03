import OMAStatements.S_mo_220490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have h : (P + Q) * (P + Q) = (P + Q) + (P * Q + Q * P) := by
    calc (P + Q) * (P + Q)
        = P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = P + P * Q + Q * P + Q := by rw [hP, hQ]
      _ = (P + Q) + (P * Q + Q * P) := by abel
  rw [h, add_eq_left]
