import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1
import Mathlib

/-! The cutoff (10 ^ 24) is smaller than the power of three forced by the factorization bound. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ _ h500 _ _ _ _ _ hn
  exfalso
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h500
  have hdvd : 3 ^ 51 ∣ n :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn0).2
      ((by decide : 51 ≤ 501).trans h500)
  have hlarge : (3 : ℕ) ^ 51 ≤ 10 ^ 24 :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans hn
  exact (by norm_num : (10 : ℕ) ^ 24 < 3 ^ 51).not_ge hlarge
