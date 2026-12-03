import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41
import Mathlib

/-!
A constraint on the largest prime factor of a unitary perfect number.
The unitary-divisor product formula is from the parent reduction by @adammcarter.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ :=
    (Nat.prime_iff.mp hPprime).exists_mem_finset_dvd hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrpos := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hexp : n.factorization r = 1 := by omega
    rw [hexp, pow_one] at hdiv
    have hrle := hmax r hr
    have hPle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdiv
    have hrodd := hrprime.odd_of_ne_two hr2
    have hPodd := hPprime.odd_of_ne_two (by
      have := hrprime.two_le
      omega)
    rw [Nat.odd_iff] at hrodd hPodd
    have hrP : r = P := by omega
    subst r
    exact hPprime.not_dvd_one ((Nat.dvd_add_left (dvd_rfl : P ∣ P)).mp hdiv)
