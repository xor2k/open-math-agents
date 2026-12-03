import OMAStatements.S_oeis_a335412
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) = 1 - X^1 - X^2 + X^3 - X^10 + X^11 + X^12 - X^13 := by ring
  have hR : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) = C (3 : ℤ) * X ^ 1 + C (9 : ℤ) * X ^ 2 + C (24 : ℤ) * X ^ 3 + C (6 : ℤ) * X ^ 4 + C (42 : ℤ) * X ^ 5 + C (6 : ℤ) * X ^ 6 + C (42 : ℤ) * X ^ 7 + C (6 : ℤ) * X ^ 8 + C (42 : ℤ) * X ^ 9 + C (-30 : ℤ) * X ^ 10 + C (75 : ℤ) * X ^ 11 + C (33 : ℤ) * X ^ 12 + C (-18 : ℤ) * X ^ 13 := by
    simp only [map_ofNat, map_neg, Int.reduceNeg]
    ring
  rw [hD, hR]
  ext n
  conv_rhs => simp only [map_add, coeff_C_mul_X_pow]
  conv_lhs => simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [OMA.S_oeis_a335412.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp [OMA.S_oeis_a335412.a]
    ring
