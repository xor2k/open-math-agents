import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41
import Mathlib

/-! The largest prime factor of a unitary perfect number divides one plus its exact
power of two or one plus an exact odd prime power of exponent at least two. -/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hPprime) _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [add_comm, Nat.factorization_def n Nat.prime_two] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hpow
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hdiv
    have hrle := hmax r hr
    have hPle := Nat.le_of_dvd (by omega : 0 < 1 + r) hdiv
    by_cases heq : r = P
    · subst r
      exact hPprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl P)).mpr hdiv)
    · have hP2 : P ≠ 2 := by
        have := hrprime.two_le
        omega
      have hrodd := Nat.odd_iff.mp (hrprime.odd_of_ne_two hr2)
      have hPodd := Nat.odd_iff.mp (hPprime.odd_of_ne_two hP2)
      omega
