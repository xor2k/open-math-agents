import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R41
import Mathlib

/-!
# The largest prime factor of a unitary perfect number

The proof uses @adammcarter's product formula for the sum of unitary divisors.
-/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hexp := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hpow
    have hsingle : n.factorization r = 1 := by omega
    rw [hsingle, pow_one] at hdiv
    have hr_le := hmax r hr
    have hr_ge := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hr_odd := hrprime.eq_two_or_odd.resolve_left hr2
    have hP_odd := hPprime.eq_two_or_odd.resolve_left hP2
    have hle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdiv
    have heq : r = P := by omega
    rw [heq] at hdiv
    exact hPprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl P)).mpr hdiv)
