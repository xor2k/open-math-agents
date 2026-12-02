import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3
import Mathlib

/-! Divisibility of `1 + p ^ e` by `3`, determined by `p % 3` and the parity of `e`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3.H1 := by
  intro p e
  have key : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    rw [pow_mul, Nat.pow_mod]
    norm_num
  constructor
  · rintro ⟨hp, k, hk⟩
    subst hk
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, Nat.mul_mod, key]
    omega
  · rintro (hp | ⟨hp, k, hk⟩)
    · have h : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]; simp
      omega
    · subst hk
      have h : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, key]
      omega
