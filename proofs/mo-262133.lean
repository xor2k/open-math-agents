import OMAStatements.S_mo_262133

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN0]
  · ring
