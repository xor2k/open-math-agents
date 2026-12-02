import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1_H2_R41
import Mathlib

/-! If the smallest odd prime factor `p` of a unitary perfect number occurs to exponent one,
then every prime divisor of `p + 1` is two. -/

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hp_dvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa only [hfac, pow_one, Nat.add_comm 1 p, hsum] using h
  refine ⟨(p + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hr_dvd
  by_contra hr2
  have hr_not_dvd_two : ¬ r ∣ 2 := fun h =>
    hr2 ((Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp h)
  have hr_dvd_n := (hr.dvd_mul.mp (hr_dvd.trans hp_dvd)).resolve_left hr_not_dvd_two
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_n, hnpos.ne'⟩
  obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have hsplit : p + 1 = 2 * (k + 1) := by omega
  rw [hsplit] at hr_dvd
  have hr_le := Nat.le_of_dvd (Nat.succ_pos k)
    ((hr.dvd_mul.mp hr_dvd).resolve_left hr_not_dvd_two)
  have hpr := hmin r hr_mem hr2
  have := hr.two_le
  omega
