import OMAStatements.S_oeis_a299286

open OMA.S_oeis_a299286
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := by
  have productExpansion (f : PowerSeries ℤ) :
      f * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) =
        f - (3 : ℕ) • (f * X ^ 1) + (3 : ℕ) • (f * X ^ 2) -
          f * X ^ 3 - f * X ^ 4 + (3 : ℕ) • (f * X ^ 5) -
          (3 : ℕ) • (f * X ^ 6) + f * X ^ 7 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have numeratorExpansion :
      (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 :
        PowerSeries ℤ) =
        1 + (8 : ℕ) • (X ^ 1) + (14 : ℕ) • (X ^ 2) +
          (17 : ℕ) • (X ^ 3) + (14 : ℕ) • (X ^ 4) + (8 : ℕ) • (X ^ 5) + X ^ 6 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  rw [productExpansion, numeratorExpansion]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul, coeff_mk, coeff_mul_X_pow', coeff_one, coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [a] <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub,
      Nat.add_zero, mul_zero, add_zero]
    have recurrence :
        a (k + 7) = 3 * a (k + 6) - 3 * a (k + 5) + a (k + 4) + a (k + 3) -
          3 * a (k + 2) + 3 * a (k + 1) - a k := by
      simp only [a, Nat.add_zero]
    rw [recurrence]
    ring
