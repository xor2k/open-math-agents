import OMAStatements.S_mo_184898

open OMA.S_mo_184898

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    linear_combination hx
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    ring
