import OMAStatements.S_mo_445748

open OMA.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A inst x y ht hdiv hne
  rw [hdiv] at ht hne
  refine ⟨hne, ?_, ?_⟩
  · simpa only [add_assoc] using ht
  · intro hy
    exact hne (by simp [hy])
