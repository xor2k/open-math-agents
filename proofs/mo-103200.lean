import OMAStatements.S_mo_103200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103200.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 1
  rw [Nat.one_add] at hy
  exact Nat.succ_ne_zero y hy
