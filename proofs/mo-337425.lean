import OMAStatements.S_mo_337425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337425.main := by
  constructor
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp
    ring
  · nlinarith [Real.pi_gt_three]
