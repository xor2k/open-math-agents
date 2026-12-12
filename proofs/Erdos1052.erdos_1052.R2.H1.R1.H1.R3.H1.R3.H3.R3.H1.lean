import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R3.H1 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k => by
    rw [Nat.pow_mod]; norm_num
  have h2even : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := fun k => by
    rw [pow_mul]; norm_num; exact h4 k
  have h2odd : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := fun k => by
    rw [pow_succ, Nat.mul_mod, h2even k]
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.pow_mod, hp, h2odd k]
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩) h
    · have hm := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.pow_mod, hp, one_pow] at hm
      omega
    · have hm := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.pow_mod, hp, show k + k = 2 * k by omega, h2even k] at hm
      omega
