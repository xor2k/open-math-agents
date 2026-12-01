import OMAStatements.S_mo_233553

open OMA.S_mo_233553

/-- The nonzero messages of the displayed generator matrix all give weight at least four,
and the sum of its first two rows has weight four. -/
theorem OMA.solution : type_of% @OMA.S_mo_233553.main := by
  constructor
  · decide +kernel
  · exact ⟨![1, 1, 0, 0, 0], by decide⟩
