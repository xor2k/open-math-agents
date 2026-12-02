import OMAStatements.S_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk ⟨hcount, hmin⟩
    rcases eq_or_lt_of_le hk with rfl | hk1
    · simp at hcount
    · have h1 := hmin 1 hk1
      simp [hk1.ne'] at h1
  · intro ⟨hcount, _⟩
    simp at hcount
  · refine ⟨by decide, ?_⟩
    intro b hb
    interval_cases b <;> decide
