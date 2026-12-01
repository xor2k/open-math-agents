import OMAStatements.S_mo_123034

theorem OMA.solution : type_of% @OMA.S_mo_123034.main := by
  intro Component _ Vertex _ _
  refine ⟨fun c v w => dist v w, fun _ _ _ => rfl, ?_⟩
  intro c u v
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).2 fun w => by
      simpa only [Real.dist_eq] using abs_dist_sub_le u v w
  · calc
      dist u v = dist (dist u v) (dist v v) := by
        rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      _ ≤ dist (fun w => dist u w) (fun w => dist v w) :=
        dist_le_pi_dist (fun w => dist u w) (fun w => dist v w) v
