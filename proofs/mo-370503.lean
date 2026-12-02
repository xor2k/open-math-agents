import OMAStatements.S_mo_370503

/-- At `h = k = 0` and `C = 1`, the proposed function is constant with value `1`.
At `x = 1`, the differential equation then requires `1 = 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro hAll
  have hEq := hAll 0 0 (Or.inr (Or.inl rfl)) 1 1
  simp [OMA.S_mo_370503.f] at hEq
