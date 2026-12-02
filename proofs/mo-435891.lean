import OMAStatements.S_mo_435891
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  constructor
  · skip
    ext n
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff]
    · rw [coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      rcases n with _ | m
      · simp
      · rw [coeff_succ_X_mul]
        simp [coeff_derivative, Nat.factorial_succ]
        ring
  · skip
    ext n
    rcases n with _ | n
    · simp
    · rw [mul_assoc, ← map_ofNat (C (R := ℚ)) 2, coeff_C_mul, coeff_succ_X_mul, coeff_rescale]
      simp
      have h : (n+1)^2 = n^2+2*n+1 := by ring
      rw [h, pow_succ, pow_add, pow_add, pow_mul]
      norm_num
      have h4 : (4:ℚ)^n = 2^(n*2) := by rw [pow_mul, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4]
      ring
