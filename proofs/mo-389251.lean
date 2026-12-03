import OMAStatements.S_mo_389251
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _hk
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : q ^ ((k + j) ^ 2) = q ^ (k ^ 2) * q ^ (2 * k * j) * q ^ (j ^ 2) := by
    have hexp : (k + j) ^ 2 = k ^ 2 + 2 * k * j + j ^ 2 := by ring
    rw [hexp, pow_add, pow_add]
  have hq2 : q ^ (2 * k * j) = Complex.exp (Complex.I * (k : ℂ)) ^ j := by
    have hq_sq : q ^ 2 = Complex.exp Complex.I := by
      dsimp [q]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have h1 : 2 * k * j = 2 * (k * j) := by ring
    rw [h1, pow_mul, hq_sq, pow_mul, ← Complex.exp_nat_mul, mul_comm (k : ℂ) Complex.I]
  rw [hpow, hq2]
  have hqk : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq
  have hqj : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq
  field_simp [hqk, hqj]
