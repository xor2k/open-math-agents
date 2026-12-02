import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hpow
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hEven : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp₂
    exact ⟨k + 1, by omega⟩
  -- The product identity gives divisibility by the contribution of the prime p.
  -- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
  have hDiv : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hpow, pow_one, Nat.add_comm 1 p] at h
    exact h
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q hq hqDiv
  by_contra hq₂
  have hCoprime := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq₂)
  have hqDivN : q ∣ n := hCoprime.symm.dvd_of_dvd_mul_left (hqDiv.trans hDiv)
  have hLower := hmin q (hq.mem_primeFactors hqDivN hn.2.ne') hq₂
  have hUpper : 2 * q ≤ p + 1 :=
    Nat.le_of_dvd (Nat.succ_pos p) (hCoprime.mul_dvd_of_dvd_of_dvd hEven hqDiv)
  have hpLower := hpPrime.two_le
  omega
