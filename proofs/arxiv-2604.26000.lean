import OMAStatements.S_arxiv_2604_26000

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_26000.main := by
  intro V _ _ p q slope _ start hStart
  constructor
  · rintro ⟨length, finish, hLength, hFinish, hEdge⟩
    refine ⟨start / length, finish / length, div_pos hStart hLength,
      div_pos hFinish hLength, ?_⟩
    have hDisplacement : length • slope = start • (-p) + finish • q := by
      rw [smul_neg, ← hEdge, neg_add_cancel_left]
    calc
      slope = length⁻¹ • (length • slope) := by
        rw [smul_smul, inv_mul_cancel₀ hLength.ne', one_smul]
      _ = (start / length) • (-p) + (finish / length) • q := by
        rw [hDisplacement, smul_add, smul_smul, smul_smul]
        simp only [div_eq_mul_inv, mul_comm length⁻¹]
  · rintro ⟨a, b, ha, hb, hSlope⟩
    have hLength : 0 < start / a := div_pos hStart ha
    refine ⟨start / a, b * (start / a), hLength, mul_pos hb hLength, ?_⟩
    rw [hSlope, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne',
      smul_neg, add_neg_cancel_left, mul_comm (start / a) b]
