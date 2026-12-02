import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1
import Mathlib

/-! The number of odd prime factors is bounded by the exponent of two in the unitary divisor sum. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H3_R1.H2 := by
  intro n hn
  -- Apply the unitary divisor product formula from Erdos1052.erdos_1052.R2.
  have hprod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hdvd : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hodd := (Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2
    exact even_iff_two_dvd.mp (odd_one.add_odd hodd.pow)
  have hcount := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn.2.ne')).mp hdvd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hcount
  have herase := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega
