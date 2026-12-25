import OMAStatements.S_mo_390238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390238.main := by
  intro G _ F f
  constructor
  · intro h x z
    rw [mul_assoc, h, inv_mul_cancel_right]
  · intro h x y
    rw [← h x (y * F x), ← mul_assoc, mul_inv_cancel_right]
