import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime
if it occurs to the first power. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  -- Use the unitary-divisor sum and product identities from Erdos1052.erdos_1052.R1.
  obtain ⟨hnpos, hprod⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hprod]
    simpa [hfac, add_comm] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hpodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp₂
  have hprimeFactors : ∀ r ∈ (p + 1).primeFactors, r = 2 := by
    intro r hr
    by_contra hr₂
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrdvd := Nat.dvd_of_mem_primeFactors hr
    have hrn : r ∣ n :=
      (hrprime.dvd_mul.mp (hrdvd.trans hdvd)).resolve_left
        (fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hrprime Nat.prime_two).mp h))
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hrprime, hrn, hnpos.ne'⟩) hr₂
    have hle' : r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hrdvd
    have hrodd := hrprime.eq_two_or_odd.resolve_left hr₂
    have heq : r = p := by omega
    subst r
    exact hrprime.not_dvd_one (by simpa using Nat.dvd_sub hrdvd (dvd_refl p))
  have htwo : 2 ∈ (p + 1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, Nat.succ_ne_zero p⟩
    exact even_iff_two_dvd.mp (Nat.odd_iff.mpr hpodd).add_one
  have hsingleton : (p + 1).primeFactors = {2} := by
    ext r
    simp only [Finset.mem_singleton]
    exact ⟨hprimeFactors r, fun h => h ▸ htwo⟩
  refine ⟨(p + 1).factorization 2, ?_⟩
  simpa only [hsingleton, Finset.prod_singleton] using
    Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
