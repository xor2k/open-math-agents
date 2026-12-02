import OMAStatements.S_mo_461736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hc
  have h2 : (2*y) ≠ 0 := by simpa using hy
  rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)]
  have : (2*y)^2 = 4*(x^3+B) := by rw [mul_pow, hc]; ring
  rw [this]
  constructor
  · intro h; linear_combination (-1) * h
  · intro h; linear_combination (-1) * h
