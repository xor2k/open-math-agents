import OMAStatements.S_mo_396317

theorem OMA.solution : type_of% @OMA.S_mo_396317.main := by
  intro G _ p _ h
  exact ⟨isCyclic_of_prime_card h, isSimpleGroup_of_prime_card h⟩
