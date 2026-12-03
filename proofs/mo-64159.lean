import OMAStatements.S_mo_64159
import Mathlib

open OMA.S_mo_64159

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y hf hg
  have hx : x = 1 := sub_eq_zero.mp hg
  subst x
  have hy_sq : y ^ 2 = 0 := by
    linear_combination hf
  have hy : y = 0 := by
    simpa only [pow_two, mul_eq_zero, or_self] using hy_sq
  simp [hy]
