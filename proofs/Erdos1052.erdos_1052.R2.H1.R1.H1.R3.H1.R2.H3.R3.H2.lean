import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R3
import Mathlib

/-! Each base `p ≡ 2 (mod 3)` with odd exponent gives a factor `1 + p^e` divisible by `3`, so the three-adic valuation of the product is at least the number of such bases. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R2_H3_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hpP, h2, ho⟩ := hp
        have h1 : p + 1 ∣ p ^ e p + 1 ^ e p := Odd.nat_add_dvd_pow_add_pow p 1 ho
        have h3 : 3 ∣ p + 1 := by omega
        have h4 : 3 ∣ 1 + p ^ e p := by
          have := h3.trans h1
          simpa [add_comm] using this
        exact (Nat.prime_three.factorization_pos_of_dvd (hne p hpP) h4)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
