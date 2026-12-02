import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finset.card_filter]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · obtain ⟨h2, k, hk⟩ := h
    have h3 : 3 ∣ 1 + p ^ e p := by
      have : p ^ e p % 3 = 2 := by
        rw [Nat.pow_mod, h2, hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      omega
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (hne p hp) h3
  · exact Nat.zero_le _
