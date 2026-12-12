import OMAStatements.S_mo_434052

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X), Matrix.trace]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, Pi.single_apply, ← Finset.sum_filter]
