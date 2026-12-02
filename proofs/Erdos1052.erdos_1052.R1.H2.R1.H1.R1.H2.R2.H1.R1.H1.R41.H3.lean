import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41
import Mathlib

/-! Graham's largest-prime lemma for unitary perfect numbers. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime := Nat.prime_of_mem_primeFactors hP
  -- The product identity is from reduction Erdos1052.erdos_1052.R1.
  have hdvd : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hdvd
  by_cases hr2 : r = 2
  · subst r
    left
    simpa [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv
  right
  refine ⟨r, hr, hr2, ?_, hdiv⟩
  have hrprime := Nat.prime_of_mem_primeFactors hr
  have hexp := (hrprime.dvd_iff_one_le_factorization hn.2.ne').mp
    (Nat.dvd_of_mem_primeFactors hr)
  by_contra hrepeat
  have hone : n.factorization r = 1 := by omega
  rw [hone, pow_one] at hdiv
  have hrle := hmax r hr
  have hrmin := hrprime.two_le
  have hP2 : P ≠ 2 := by omega
  have hrodd := Nat.odd_iff.mp (hrprime.odd_of_ne_two hr2)
  have hPodd := Nat.odd_iff.mp (hPprime.odd_of_ne_two hP2)
  have hPle : P ≤ 1 + r := Nat.le_of_dvd (by omega) hdiv
  have heq : r = P := by omega
  subst r
  exact hPprime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_rfl : P ∣ P)).mpr hdiv)
