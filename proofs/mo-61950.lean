import OMAStatements.S_mo_61950

theorem OMA.solution : type_of% @OMA.S_mo_61950.main := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ⟨AlgHom.id ℝ ℂ⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := h Complex.I
    have him := congr_arg Complex.im hr
    simp at him
  · refine ⟨fun f => ?_⟩
    have h1 : f Complex.I ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    linarith [sq_nonneg (f Complex.I)]
