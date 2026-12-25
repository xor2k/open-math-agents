import OMAStatements.S_mo_265221

open OMA.S_mo_265221

theorem OMA.solution : type_of% @OMA.S_mo_265221.main := by
  intro N hN
  constructor
  · rintro ⟨d, ⟨m, rfl⟩, iso, co⟩
    have hd : 0 < d := Nat.pos_of_mul_pos_right hN
    have hm : 0 < m := Nat.pos_of_mul_pos_left hN
    have h1 : m ∣ d := by
      have := iso d d dvd_rfl dvd_rfl
      exact Nat.dvd_of_mul_dvd_mul_left hd this
    have h2 : d ∣ m := by
      apply co m
      rintro y ⟨t, rfl⟩
      exact ⟨t, by ring⟩
    have : d = m := Nat.dvd_antisymm h2 h1
    subst this
    exact ⟨d, rfl⟩
  · rintro ⟨m, rfl⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_left hN
    refine ⟨m, dvd_mul_right m m, ?_, ?_⟩
    · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a * b, by ring⟩
    · intro x hx
      have := hx m dvd_rfl
      exact Nat.dvd_of_mul_dvd_mul_right hm this
