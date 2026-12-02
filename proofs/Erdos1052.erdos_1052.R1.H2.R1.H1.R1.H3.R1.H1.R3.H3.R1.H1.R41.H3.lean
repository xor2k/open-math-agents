import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41
import Mathlib

/-! The largest prime factor of a unitary perfect number divides a factor of the unitary
divisor sum arising from a power of two or from an odd prime with exponent at least two. -/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hdiv
    exact Or.inl hdiv
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hexp := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hdiv
    -- An even multiple of an odd prime is at least twice that prime.
    have heven : 2 ∣ 1 + r := ((by decide : Odd (1 : ℕ)).add_odd
      (hrprime.odd_of_ne_two hr2)).two_dvd
    have hcop := (Nat.coprime_primes Nat.prime_two hPprime).mpr (Ne.symm hP2)
    have hbound := Nat.le_of_dvd (by omega : 0 < 1 + r)
      (hcop.mul_dvd_of_dvd_of_dvd heven hdiv)
    omega
