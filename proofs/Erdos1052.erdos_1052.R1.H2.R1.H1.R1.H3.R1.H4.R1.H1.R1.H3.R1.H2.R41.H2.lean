import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41
import Mathlib

/-! Every odd prime divisor of the successor of the smallest odd prime would
itself divide the unitary perfect number and be smaller than that prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hpow
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  have hEven : 2 ∣ p + 1 :=
    even_iff_two_dvd.mp (hpPrime.odd_of_ne_two hp2).add_one
  have hn0 := (Nat.mem_primeFactors.mp hp).2.2
  have hnext0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hOnlyTwo : ∀ r ∈ (p + 1).primeFactors, r = 2 := by
    intro r hr
    by_contra hr2
    obtain ⟨hrPrime, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrCoprime := (Nat.coprime_primes hrPrime Nat.prime_two).mpr hr2
    -- adapted from `dvd_two_mul_of_src` in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.lean
    have hrDvd : r ∣ 2 * n := by
      apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hp
      simpa only [hpow, pow_one, add_comm] using hrd
    have hrn := hrCoprime.dvd_of_dvd_mul_left hrDvd
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hrPrime, hrn, hn0⟩) hr2
    have hrBound := Nat.le_of_dvd (Nat.succ_pos p)
      (hrCoprime.mul_dvd_of_dvd_of_dvd hrd hEven)
    have hpLower := hpPrime.two_le
    omega
  refine ⟨(p + 1).factorization 2, Nat.eq_pow_of_factorization_eq_single hnext0 ?_⟩
  ext r
  by_cases hr : r = 2
  · subst r
    simp
  · rw [Finsupp.single_eq_of_ne hr]
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    exact fun h => hr (hOnlyTwo r h)
