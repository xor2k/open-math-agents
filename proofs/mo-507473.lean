import OMAStatements.S_mo_507473

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507473.main) := by
  intro h
  exact ((h 1 1 Nat.zero_lt_one Nat.zero_lt_one).1 rfl).1 rfl
