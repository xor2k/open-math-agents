import OMAStatements.S_mo_141883

theorem OMA.solution : type_of% @OMA.S_mo_141883.main := by
  by_cases h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 ∧
        (3 / 2 : ℝ) * Real.logb 2 n ≤ (G.girth : ℝ)
  · left
    exact ⟨3 / 2, by norm_num, h⟩
  · right
    push_neg at h
    refine ⟨3 / 2, by norm_num, ?_⟩
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun n hn G hG => le_of_lt (hN n hn G hG)⟩
