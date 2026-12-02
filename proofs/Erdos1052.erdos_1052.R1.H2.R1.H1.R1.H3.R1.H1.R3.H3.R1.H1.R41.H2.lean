import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if its exponent is one. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  have hpOdd := hpPrime.odd_of_ne_two hp₂
  have hdiv : p + 1 ∣ 2 * n :=
    dvd_two_mul_of_src hn hp (by simp [hfac, Nat.add_comm])
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrDiv
  by_contra hr₂
  have hrCop := cop2 hr hr₂
  have hrn := dvd_of_dvd_two_mul hrCop (hrDiv.trans hdiv)
  have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr₂
  obtain ⟨k, hk⟩ := hpOdd
  have hrHalf : r ∣ k + 1 :=
    dvd_of_dvd_two_mul hrCop (by rwa [show 2 * (k + 1) = p + 1 by omega])
  have hrLe := Nat.le_of_dvd (Nat.succ_pos k) hrHalf
  have hpLe := hpPrime.two_le
  omega
