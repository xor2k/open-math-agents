import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, (1 + p ^ e p) ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), ((1 + p ^ e p).factorization 3) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨_, h2, k, hk⟩ := hp
        have hd : 3 ∣ 1 + p ^ e p := by
          rw [hk, pow_succ, pow_mul, Nat.dvd_iff_mod_eq_zero]
          simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h2]
        have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (hne p ‹_›)).1 hd
        exact this
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
