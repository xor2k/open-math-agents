import OMAStatements.S_mo_318938

theorem OMA.solution : type_of% @OMA.S_mo_318938.main := by
  intro ι dim weight dim_pos _ inversion
  have weight_eq (i : ι) : weight i = (dim i : ℝ) := by
    simpa [Finsupp.sum_single_index] using inversion (Finsupp.single i (1 : ℝ))
  refine ⟨weight_eq, ?_⟩
  constructor
  · intro weight_inv i
    have one_le_dim : 1 ≤ (dim i : ℝ) := by
      exact_mod_cast dim_pos i
    have dim_pos_real : 0 < (dim i : ℝ) := by positivity
    have dim_le_one : (dim i : ℝ) ≤ 1 := by
      rw [← weight_eq i, weight_inv i]
      exact (inv_le_one₀ dim_pos_real).2 one_le_dim
    exact_mod_cast le_antisymm dim_le_one one_le_dim
  · intro dim_eq i
    simp [weight_eq i, dim_eq i]
