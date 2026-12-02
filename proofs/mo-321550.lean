import OMAStatements.S_mo_321550

-- adapted from `isPoly_of_norm_le_pow` in proofs/erdos-514.lean
theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf ⟨C, hC⟩ z w
  have hb : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨C, ?_⟩
    rintro _ ⟨u, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hC u
  exact hf.apply_eq_apply_of_bounded hb z w
