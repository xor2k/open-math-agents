import OMAStatements.S_oeis_a016729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := by
  open PowerSeries OMA.S_oeis_a016729 in
  ext n
  have h : PowerSeries.mk a * (X ^ 7 - X ^ 6 - X + 1) = PowerSeries.mk a * X^7 - PowerSeries.mk a * X^6 - PowerSeries.mk a * X^1 + PowerSeries.mk a := by ring
  have h2 : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) = C (-2) * X^7 + X^6 + X^5 + X^2 + X := by
    simp only [map_neg, map_ofNat]; ring
  rw [h, h2]
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_X, coeff_mk]
  rcases n with _|_|_|_|_|_|_|_|n
  all_goals first
    | (simp [a]; done)
    | skip
  have e1 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 7 = n + 1 := by omega
  have e2 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 6 = n + 2 := by omega
  have e3 : n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 1 = n + 7 := by omega
  simp only [e1, e2, e3, a]
  simp
  ring
