import OMAStatements.S_mo_137884

open OMA.S_mo_137884

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_137884.main := by
  have hImages : images = insert (0, 0) candidates := by decide
  refine ⟨hImages, by decide, ?_, by decide, by decide⟩
  intro v hv
  rw [hImages]
  simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(2, -1), by decide, by decide⟩
  · exact ⟨(-1, 2), by decide, by decide⟩
  · exact ⟨(1, 1), by decide, by decide⟩
  · exact ⟨(-2, 1), by decide, by decide⟩
  · exact ⟨(1, -2), by decide, by decide⟩
  · exact ⟨(-1, -1), by decide, by decide⟩
