import OMAStatements.S_mo_94901

open OMA.S_mo_94901

theorem OMA.solution : type_of% @OMA.S_mo_94901.main := by
  intro K _ k n m x a t ha
  dsimp only
  refine ⟨ha, ?_, ?_⟩
  · intro i
    exact mul_div_cancel_left₀ (x i) ha
  · apply le_antisymm
    · change Subfield.closure _ ≤ _
      rw [Subfield.closure_le]
      rintro y (hy | ⟨j, rfl⟩)
      · exact Subfield.subset_closure (Or.inl hy)
      · cases j with
        | inl i =>
          show (a.val * x i) / a.val ∈ chartField k x
          rw [mul_div_cancel_left₀ (x i) ha]
          exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
        | inr j =>
          show (t j).val / a.val ∈ chartField k x
          exact div_mem (t j).2 a.2
    · change Subfield.closure _ ≤ _
      rw [Subfield.closure_le]
      rintro y (hy | ⟨i, rfl⟩)
      · exact Subfield.subset_closure (Or.inl hy)
      · have hi : completeCoordinates k x a t (some (.inl i)) /
            completeCoordinates k x a t none = x i :=
          mul_div_cancel_left₀ (x i) ha
        rw [← hi]
        exact Subfield.subset_closure (Or.inr ⟨.inl i, rfl⟩)
