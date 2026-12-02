import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41
import Mathlib

/-!
If the smallest odd prime factor `p` occurs with exponent one, any odd prime divisor of `p + 1`
divides both `n` and `(p + 1) / 2`, contradicting the minimality of `p`.
The final prime-power criterion follows @lozeio's proof of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpGe := hpPrime.two_le
  have hpDvd : p + 1 ∣ 2 * n :=
    dvd_two_mul_of_src hn hp (by simp [hfac, Nat.add_comm])
  have hTwo : 2 ∣ p + 1 := by
    have := hpPrime.mod_two_eq_one_iff_ne_two.mpr hp₂
    omega
  obtain ⟨k, hk⟩ := hTwo
  refine ⟨(p + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hqDvd
  by_contra hq₂
  have hcop := (Nat.coprime_primes hq Nat.prime_two).mpr hq₂
  have hqn : q ∣ n := hcop.dvd_of_dvd_mul_left (hqDvd.trans hpDvd)
  have hpq := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq₂
  have hqk : q ∣ k := hcop.dvd_of_dvd_mul_left (hk ▸ hqDvd)
  have hqLe := Nat.le_of_dvd (by omega : 0 < k) hqk
  omega
