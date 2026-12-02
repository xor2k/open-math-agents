import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpprime := Nat.prime_of_mem_primeFactors hp
  -- The unitary divisor sum and product identities are from Erdos1052.erdos_1052.R2.
  obtain ⟨hnpos, hprod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← hprod]
    simpa [hfac, add_comm] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  refine ⟨(p + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrdiv
  by_contra hr₂
  have cancel_two {m : ℕ} (hm : r ∣ 2 * m) : r ∣ m :=
    (hr.dvd_mul.mp hm).resolve_left fun h => hr₂ ((Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp h)
  have hrn : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, cancel_two (hrdiv.trans hdiv), hnpos.ne'⟩
  obtain ⟨k, hk⟩ := hpprime.odd_of_ne_two hp₂
  have hhalf : p + 1 = 2 * (k + 1) := by omega
  have hrle : r ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) (cancel_two (hhalf ▸ hrdiv))
  have hpr := hmin r hrn hr₂
  have hpge := hpprime.two_le
  omega
