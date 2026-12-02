import OMAStatements.S_mo_397320

/-- The first edges on the unique paths to a root pair the non-root vertices with the edges. -/
theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
