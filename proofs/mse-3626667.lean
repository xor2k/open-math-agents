import OMAStatements.S_mse_3626667

open OMA.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst k
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    simp only [pow_one, ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hq]
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  have hle : q + 1 ≤ n := Nat.succ_le_of_lt hqn
  have hbound : i * (q + 1) ≤ n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hi.trans hle) hle
  have hn : 0 < n := Nat.zero_lt_of_lt hqn
  have hsq : 0 < n ^ 2 := pow_pos hn 2
  omega
