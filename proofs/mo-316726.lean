import OMAStatements.S_mo_316726

open OMA.S_mo_316726

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  constructor
  · intro l m
    constructor
    · rintro ⟨u, v, hu, _, hv, h⟩
      subst v
      have hz : u * (l - m) = 0 := calc
        u * (l - m) = u * l - m * u := by ring
        _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)
    · intro h
      subst m
      exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by simp⟩
  · intro l u v hv _ hu _
    subst v
    have hz : u * (u - 1) = 0 := calc
      u * (u - 1) = u ^ 2 - u := by ring
      _ = 0 := sub_eq_zero.mpr hu
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl ⟨h, h⟩
    · have hOne : u = 1 := sub_eq_zero.mp h
      exact Or.inr ⟨hOne, hOne⟩
