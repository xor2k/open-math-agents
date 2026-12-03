import OMAStatements.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  by_cases had : a + d = 0
  · exfalso
    have hsum : (a ^ 2 + b * c) + (a * d - b * c) = a * (a + d) := by ring
    rw [h1, h5, had, mul_zero] at hsum
    norm_num at hsum
  · have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right had
    have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right had
    subst hb hc
    simp only [mul_zero, add_zero, sub_zero] at h1 h5
    have ha : a = 1 ∨ a = -1 := sq_eq_one_iff.mp h1
    rcases ha with rfl | rfl
    · left
      refine ⟨rfl, rfl, rfl, ?_⟩
      simpa using h5
    · right
      refine ⟨rfl, rfl, rfl, ?_⟩
      linear_combination -h5
