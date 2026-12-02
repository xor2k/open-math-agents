import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h' | h'
    · exact absurd h' hp2
    · exact h'
  have hmod : p ^ e % 4 = 1 := by
    rcases h with ⟨k, hk⟩ | h
    · have : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [show e = 2 * k by omega, pow_mul, Nat.pow_mod, this]; simp
    · simp [Nat.pow_mod, h]
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * (2 * m + 1) := ⟨p ^ e / 4, by omega⟩
  rw [Nat.factorization_def _ Nat.prime_two, hm, padicValNat.mul (by norm_num) (by omega)]
  have : padicValNat 2 (2 * m + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [this]; simp
