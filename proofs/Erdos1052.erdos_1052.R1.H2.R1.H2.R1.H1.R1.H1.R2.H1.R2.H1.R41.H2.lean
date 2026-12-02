import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if it occurs once. -/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hdiv : p + 1 ∣ 2 * n := by
    have hterm : p + 1 = 1 + p ^ n.factorization p := by simp [hfac, add_comm]
    rw [hterm, ← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hrdiv
  by_contra hr₂
  have hrNotDvdTwo : ¬ r ∣ 2 := by
    simpa only [Nat.dvd_prime_two_le Nat.prime_two hr.two_le] using hr₂
  have hrn : r ∣ n :=
    (hr.dvd_mul.mp (hrdiv.trans hdiv)).resolve_left hrNotDvdTwo
  have hpr : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr₂
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp (hpPrime.odd_of_ne_two hp₂).add_one
  have hrm : r ∣ m :=
    (hr.dvd_mul.mp (hm ▸ hrdiv)).resolve_left hrNotDvdTwo
  have hrle := Nat.le_of_dvd (show 0 < m by omega) hrm
  have hpge := hpPrime.two_le
  omega
