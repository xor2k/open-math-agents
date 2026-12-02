import OMAStatements.S_mo_309838

theorem OMA.solution : type_of% @OMA.S_mo_309838.main := by
  intro G X _ _ _ _ _
  -- Counting fixed pairs by orbits gives one copy of the group per orbit.
  rw [← Fintype.card_sigma, ← Fintype.card_prod]
  exact Fintype.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup G X)
