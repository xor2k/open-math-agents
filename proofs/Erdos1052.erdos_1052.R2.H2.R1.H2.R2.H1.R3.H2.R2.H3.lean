import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H2_R2.H3 := by
  intro P e
  have hne : ∀ p ∈ P, (1 + p ^ e p) ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne]
  rw [Finsupp.finset_sum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨_, h2, k, hk⟩ := hp
        have hdvd : 3 ∣ 1 + p ^ e p := by
          rw [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h2, pow_succ, pow_mul]
          have : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
          norm_num [Nat.add_mod, Nat.mul_mod, this]
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).mp hdvd
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
