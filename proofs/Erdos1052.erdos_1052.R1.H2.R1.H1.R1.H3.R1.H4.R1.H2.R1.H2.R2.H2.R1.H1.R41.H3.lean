import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41
import Mathlib

/-! The unitary divisor product supplies a factor divisible by the largest prime. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hPprime, hPn, _⟩ := Nat.mem_primeFactors.mp hP
  -- The product identity is adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.H2.R1.lean.
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hPn 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hdiv
  right
  refine ⟨r, hr, hr2, ?_, hdiv⟩
  by_contra hsmall
  obtain ⟨hrprime, hrn, hn0⟩ := Nat.mem_primeFactors.mp hr
  have hpos := hrprime.factorization_pos_of_dvd hn0 hrn
  have hone : n.factorization r = 1 := by omega
  rw [hone, pow_one] at hdiv
  have hrle := hmax r hr
  have hPle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdiv
  have hP2 : P ≠ 2 := by
    have := hrprime.two_le
    omega
  have hrodd := Nat.odd_iff.mp (hrprime.odd_of_ne_two hr2)
  have hPodd := Nat.odd_iff.mp (hPprime.odd_of_ne_two hP2)
  have heq : P = r := by omega
  subst P
  have hunit : r ∣ 1 := by
    simpa using Nat.dvd_sub hdiv (dvd_refl r)
  exact hrprime.not_dvd_one hunit
