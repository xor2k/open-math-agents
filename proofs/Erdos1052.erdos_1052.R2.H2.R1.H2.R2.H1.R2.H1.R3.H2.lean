import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := by intro p _; positivity
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpP, h2, k, hk⟩ := hp
        have hd : 3 ∣ 1 + p ^ e p := by
          apply Nat.dvd_of_mod_eq_zero
          rw [hk, Nat.add_mod, Nat.pow_mod, h2, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (hne p hpP) hd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
