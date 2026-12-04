import OMAStatements.S_mo_284028
open OMA.S_mo_284028

theorem OMA.solution : type_of% @OMA.S_mo_284028.main := by
  refine ⟨⟨![0, 0, 1], by decide⟩, ?_, ?_, ?_⟩
  · intro m h0 h1 h3
    have e0 : m 0 = 0 := by
      simpa [ord, Fin.sum_univ_three, ray] using h0
    have e1 : m 1 = 0 := by
      simpa [ord, Fin.sum_univ_three, ray] using h1
    have e3 : m 0 + m 1 + m 2 * 2 = 2 := by
      simpa [ord, Fin.sum_univ_three, ray] using h3
    have e4 : ord m 4 = 1 := by
      simp only [ord, Fin.sum_univ_three]
      change m 0 * 1 + m 1 * 1 + m 2 * 1 = 1
      omega
    rw [e4]
    norm_num
  · funext i
    fin_cases i <;> decide
  · intro c hc
    simp [charts] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 3, 0], by decide⟩
    · exact ⟨![3, 0, 0], by decide⟩
    · exact ⟨![0, 0, 2], by decide⟩
    · exact ⟨![0, 1, 1], by decide⟩
    · exact ⟨![1, 0, 1], by decide⟩
