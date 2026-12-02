import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R3.H3 := by
  intro n hn h
  have hn0 : n ≠ 0 := hn.ne'
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    have h2 : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
      obtain ⟨hp2, hpp, _, _⟩ := hp
      have hodd : Odd p := hpp.odd_of_ne_two hp2
      have : Even (1 + p ^ n.factorization p) := by
        have := hodd.pow (n := n.factorization p)
        rcases this with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      exact even_iff_two_dvd.mp this
    exact h2.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  rw [h] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h1
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)] at h3
  rw [Nat.factorization_mul (by norm_num) hn0] at h3
  simp at h3
  have h4 : (Nat.factorization 2) 2 = 1 := by
    simpa using Nat.Prime.factorization_self Nat.prime_two
  omega
