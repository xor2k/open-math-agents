import OMAStatements.S_oeis_a335411
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335411.main := by
  have hD : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) = 1 - X^1 - X^2 + X^3 - X^10 + X^11 + X^12 - X^13 := by ring
  have hR : (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 + 45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) = C (3 : ℤ) * X ^ 1 + C (4 : ℤ) * X ^ 2 + C (11 : ℤ) * X ^ 3 + C (24 : ℤ) * X ^ 5 + C (24 : ℤ) * X ^ 7 + C (24 : ℤ) * X ^ 9 + C (-24 : ℤ) * X ^ 10 + C (45 : ℤ) * X ^ 11 + C (20 : ℤ) * X ^ 12 + C (-11 : ℤ) * X ^ 13 := by
    simp only [map_ofNat, map_neg, Int.reduceNeg]
    ring
  rw [hD, hR]
  ext n
  conv_rhs => simp only [map_add, coeff_C_mul_X_pow]
  conv_lhs => simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [OMA.S_oeis_a335411.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp [OMA.S_oeis_a335411.a]
    ring
