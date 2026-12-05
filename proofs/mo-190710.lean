import OMAStatements.S_mo_190710

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  constructor
  · intro R _ A J K B hAJ hJK
    refine ⟨sup_le hAJ Ideal.mul_le_left, ?_⟩
    intro x hx
    exact Submodule.mem_colon.mpr fun y hy => hJK (Ideal.mul_mem_mul hx hy)
  · intro R _ n M D r
    constructor
    · intro hr
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact ⟨a • M.adjugate, by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]⟩
    · rintro ⟨C, hC⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨C.det, ?_⟩
      have hdet := congrArg Matrix.det hC
      simpa only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
        mul_one] using hdet.symm
