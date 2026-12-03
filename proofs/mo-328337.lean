import OMAStatements.S_mo_328337

open OMA.S_mo_328337

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [D, map_add]
    noncomm_ring
  · simp only [D, map_mul]
    noncomm_ring
  · simp [D]
