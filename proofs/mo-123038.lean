import OMAStatements.S_mo_123038
import Mathlib

open OMA.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hpos : 0 < 1 - x ^ 2 - y ^ 2 := by
    linarith only [h]
  have hne := ne_of_gt hpos
  have hnum :
      (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 := by
    ring
  have hsum :
      1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) =
        1 / (1 - x ^ 2 - y ^ 2) := by
    apply (eq_div_iff hne).2
    rw [add_mul, one_mul, div_mul_cancel₀ _ hne]
    ring
  rw [hnum, hsum]
  apply (div_eq_iff (pow_ne_zero 2 (div_ne_zero one_ne_zero hne))).2
  rw [one_mul, div_pow, one_pow]
  apply (div_eq_div_iff (pow_ne_zero 3 hne) (pow_ne_zero 2 hne)).2
  ring
