import OMAStatements.S_oeis_a227369

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227369.main) := by
  intro h
  have := h 3
  revert this
  decide +kernel
