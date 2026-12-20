import OMAStatements.S_mo_121589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121589.main := by
  intro m τ
  show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * τ)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * m * (τ + 1) = 2 * (Real.pi : ℂ) * Complex.I * m * τ + m * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
