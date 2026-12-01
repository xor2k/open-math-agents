import OMAStatements.S_mo_426106

/-- Ulrik Buchholtz's construction takes the center of each contractible fiber. -/
theorem OMA.solution : type_of% @OMA.S_mo_426106.main := by
  intro A B R h
  refine ⟨⟨fun x => (h x).center.val, ?_⟩⟩
  intro x
  exact ⟨(h x).center.property, fun _ => rfl⟩
