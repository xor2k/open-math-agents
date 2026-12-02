import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-! Each prime `p ≡ 2 (mod 3)` with odd exponent contributes a factor 3 to `1 + p^e`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H1_R2.H3 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), ((1 + p ^ e p).factorization 3) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [Finset.mem_filter] at hp
        obtain ⟨_, h2, k, hk⟩ := hp
        have hd : 3 ∣ 1 + p ^ e p := by
          rw [← Nat.modEq_zero_iff_dvd, hk]
          have : p ≡ 2 [MOD 3] := h2
          have h3 := (this.pow (2 * k + 1))
          have : 2 ^ (2 * k + 1) ≡ 2 [MOD 3] := by
            rw [pow_succ, pow_mul]
            have : (2 ^ 2 : ℕ) ≡ 1 [MOD 3] := by decide
            simpa using (this.pow k).mul_right 2
          have h4 := (Nat.ModEq.add_left 1 (h3.trans this))
          exact h4.trans (by decide)
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by positivity)).1 hd
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
