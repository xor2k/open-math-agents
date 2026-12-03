import OMAStatements.S_mo_430934

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  refine ⟨fun a b s t u v => ?_, ?_⟩
  · simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
    ring
  · simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
