import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H2_R2_H2_R1.H3 := by
  intro r q d hdiv hperiod
  let a := r ^ d
  let m := q ^ 2
  obtain ⟨k, hk⟩ := hdiv
  change 1 + a = m * k at hk
  have hsum : a ^ 2 + m * k = 1 + a * (m * k) := by
    rw [← hk]
    ring
  have hmultiple : (m * k) % m = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨k, rfl⟩
  have hproduct : (a * (m * k)) % m = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨a * k, by ring⟩
  have hsquare : a ^ 2 % m = 1 % m := by
    calc
      a ^ 2 % m = (a ^ 2 + m * k) % m := by
        rw [Nat.add_mod, hmultiple, add_zero, Nat.mod_mod]
      _ = (1 + a * (m * k)) % m := by rw [hsum]
      _ = 1 % m := by
        rw [Nat.add_mod, hproduct, add_zero, Nat.mod_mod]
  have hbase : r ^ (2 * d) ≡ 1 [MOD q ^ 2] := by
    rw [Nat.mul_comm 2 d, pow_mul]
    exact hsquare
  obtain ⟨j, hj⟩ := hperiod
  have hpower : (r ^ (2 * d)) ^ j ≡ (1 : ℕ) ^ j [MOD q ^ 2] := by
    apply Nat.ModEq.pow
    exact hbase
  rw [hj, pow_mul]
  simpa only [one_pow] using hpower
