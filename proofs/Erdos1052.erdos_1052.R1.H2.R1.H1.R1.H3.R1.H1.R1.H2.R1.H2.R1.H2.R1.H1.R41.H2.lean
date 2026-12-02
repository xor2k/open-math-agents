import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne
if it occurs to exponent one. -/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  have hpn : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [prod_eq_two_mul hn, hfac, pow_one, Nat.add_comm 1 p] at h
    exact h
  refine ⟨(p + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hqDvd
  by_contra hq₂
  have hqn : q ∣ n :=
    (hq.dvd_mul.mp (hqDvd.trans hpn)).resolve_left fun h =>
      hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hle := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq₂
  have hupper := Nat.le_of_dvd (Nat.succ_pos p) hqDvd
  have hpOdd := (hpPrime.mod_two_eq_one_iff_ne_two).mpr hp₂
  have hqOdd := (hq.mod_two_eq_one_iff_ne_two).mpr hq₂
  have hEq : q = p := by omega
  subst q
  exact hpPrime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hqDvd)
