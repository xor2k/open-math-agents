import OMAStatements.S_mo_293360

theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x _ _ B K
  let g := gradient f x
  obtain ⟨μ, hμ⟩ : ∃ μ : F, B μ = K.starProjection (-g) :=
    LinearMap.mem_range.mp (K.starProjection_apply_mem (-g))
  refine ⟨μ, hμ, fun ν => ?_⟩
  have hν : B ν ∈ K := LinearMap.mem_range_self B.toLinearMap ν
  have hmin : ‖-g - B μ‖ ≤ ‖-g - B ν‖ := by
    rw [hμ, Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨B ν, hν⟩ : K)
  have hnorm : ‖g + B μ‖ ≤ ‖g + B ν‖ := by
    simpa only [sub_eq_add_neg, ← neg_add, norm_neg] using hmin
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) _
