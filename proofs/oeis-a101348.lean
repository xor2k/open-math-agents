import OMAStatements.S_oeis_a101348

open PowerSeries OMA.S_oeis_a101348

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have denominator :
      ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) *
        (1 - X ^ 2 + X ^ 4) ^ 2 : PowerSeries ℤ) =
        1 - X ^ 1 - X ^ 3 + X ^ 4 + C 2 * X ^ 6 - C 2 * X ^ 7 -
          C 2 * X ^ 9 + C 2 * X ^ 10 + X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16 := by
    rw [map_ofNat C]
    ring
  have numerator :
      (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 +
        2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) =
        X ^ 1 + X ^ 3 - X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 6 -
          X ^ 7 + C 2 * X ^ 8 - X ^ 9 + X ^ 10 := by
    rw [map_ofNat C]
    ring
  rw [denominator, numerator]
  apply PowerSeries.ext
  intro d
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_X_pow, coeff_C, coeff_mk]
  by_cases hd : d < 16
  · interval_cases d <;> norm_num [a]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hd)
    rw [Nat.add_comm 16 n]
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc]
    rw [a.eq_17 n]
    ring
