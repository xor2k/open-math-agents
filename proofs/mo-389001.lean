import OMAStatements.S_mo_389001

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389001.main) := by
  intro h
  obtain ⟨r, hr, _⟩ := h ∅ isCompact_empty
  exact Set.notMem_empty r hr
