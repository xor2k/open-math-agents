import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro a b c d ha hac had
    have hc : c = a * (b / a) ^ 2 := by
      apply mul_left_cancel₀ ha
      calc a * c = b ^ 2 := hac
        _ = a * (a * (b / a) ^ 2) := by field_simp
    have hd : d = a * (b / a) ^ 3 := by
      apply mul_left_cancel₀ ha
      calc a * d = b * c := had
        _ = b * (a * (b / a) ^ 2) := by rw [hc]
        _ = a * (a * (b / a) ^ 3) := by field_simp
    exact ⟨hc, hd⟩
  · intro a t
    exact ⟨by ring, by ring, by ring⟩
