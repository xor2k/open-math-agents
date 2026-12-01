import OMAStatements.S_mo_96420

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ℝ≥0∞, inferInstance, inferInstance, rfl, zero_ne_one, ?_, ?_, ?_⟩
  · intro S hS
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨b, hb⟩
    · simp at hS
    · exact ⟨b, hb, le_top⟩
  · intro a b ha hb
    rcases le_total a b with hab | hba
    · simpa only [inf_of_le_left hab] using ha
    · simpa only [inf_of_le_right hba] using hb
  · intro a S
    exact ⟨ENNReal.add_sInf, ENNReal.mul_sSup⟩
