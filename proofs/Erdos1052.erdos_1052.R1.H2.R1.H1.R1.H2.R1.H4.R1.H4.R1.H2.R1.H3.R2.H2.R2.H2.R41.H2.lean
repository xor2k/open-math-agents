import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R41
import Mathlib

/-!
For a unitary perfect number, the successor of its least odd prime factor is a power of two
when that factor occurs to the first power. The proof uses the product formula for the sum
of unitary divisors formalized by @adammcarter in the first reduction of Erdős 1052.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hfactorization
  have hp_add_dvd : p + 1 ∣ 2 * n := by
    have hdvd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hfactorization, pow_one,
      Nat.add_comm 1 p] at hdvd
    exact hdvd
  have htwo_dvd : 2 ∣ p + 1 :=
    even_iff_two_dvd.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne_two).add_one
  have hsupport : (p + 1).primeFactors = {2} := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
      apply Finset.mem_singleton.mpr
      by_contra hq_ne_two
      have hcoprime := (Nat.coprime_primes hq_prime Nat.prime_two).mpr hq_ne_two
      have hq_dvd_n := hcoprime.dvd_of_dvd_mul_left (hq_dvd.trans hp_add_dvd)
      have hp_le_q := hmin q (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, hn.2.ne'⟩) hq_ne_two
      have hq_mul_le := Nat.le_of_dvd (Nat.succ_pos p)
        (hcoprime.mul_dvd_of_dvd_of_dvd hq_dvd htwo_dvd)
      have hq_two_le := hq_prime.two_le
      omega
    · exact Finset.singleton_subset_iff.mpr
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo_dvd, Nat.succ_ne_zero p⟩)
  have hprod := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
  rw [hsupport, Finset.prod_singleton] at hprod
  exact ⟨_, hprod⟩
