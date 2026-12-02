import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨_, h2, ho⟩ := Finset.mem_filter.mp hp
        have hd : 3 ∣ 1 + p ^ e p := by
          rw [← ZMod.natCast_eq_zero_iff]
          have : (p : ZMod 3) = -1 := by
            have : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by simp
            rw [this, h2]; decide
          push_cast
          rw [this, ho.neg_one_pow]; ring
        exact (Nat.prime_three.factorization_pos_of_dvd (by positivity) hd)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
