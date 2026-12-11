import OMAStatements.S_mo_315393

theorem OMA.solution : type_of% @OMA.S_mo_315393.main := by
  have h₂ : bernoulli 2 = 1 / 6 := by
    simpa only [one_div] using bernoulli_two
  refine ⟨h₂, ?_, fun _ hk hgt => bernoulli_eq_zero_of_odd hk hgt⟩
  intro p hp hd
  rw [h₂] at hd
  have hnum : (1 / 6 : ℚ).num = 1 := by norm_num
  rw [hnum] at hd
  have hd' : p ∣ 1 := Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from hd)
  exact hp.ne_one (Nat.dvd_one.mp hd')
