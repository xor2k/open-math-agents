import OMAStatements.S_mo_455736

open OMA.S_mo_455736

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_cases hzero : p % 3 = 0
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hzero)
  · by_cases hone : p % 3 = 1
    · have hd : 3 ∣ 2 * p + 1 := by
        exact ⟨2 * (p / 3) + 1, by omega⟩
      rcases (Nat.dvd_prime hplus).mp hd with h | h <;> omega
    · have hd : 3 ∣ 2 * p - 1 := by
        exact ⟨2 * (p / 3) + 1, by omega⟩
      rcases (Nat.dvd_prime hminus).mp hd with h | h
      · omega
      · exact Or.inl (by omega)
