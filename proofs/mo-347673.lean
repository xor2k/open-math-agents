import OMAStatements.S_mo_347673

theorem OMA.solution : type_of% @OMA.S_mo_347673.main := by
  intro 𝕜 _ X _ _ _ hsurj
  rw [(NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 X).isCompact_iff]
  have himg :
      NormedSpace.inclusionInDoubleDualWeak 𝕜 X ''
          (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1) =
        WeakDual.toStrongDual ⁻¹'
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).2 ?_
      have hnorm :
          ‖WeakDual.toStrongDual
              (NormedSpace.inclusionInDoubleDualWeak 𝕜 X (toWeakSpace 𝕜 X x))‖ =
            ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := X)).norm_map x
      rw [hnorm]
      exact mem_closedBall_zero_iff.1 hx
    · intro hy
      obtain ⟨x, hx⟩ := hsurj (WeakDual.toStrongDual y)
      refine ⟨toWeakSpace 𝕜 X x, ⟨x, ?_, rfl⟩, ?_⟩
      · refine mem_closedBall_zero_iff.2 ?_
        have hnorm : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
          (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := X)).norm_map x
        rw [← hnorm, hx]
        exact (mem_closedBall_zero_iff (E := StrongDual 𝕜 (StrongDual 𝕜 X))).1 hy
      · exact WeakDual.toStrongDual.injective hx
  rw [himg]
  exact WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1
