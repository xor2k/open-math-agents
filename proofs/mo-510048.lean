import OMAStatements.S_mo_510048

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ _
  constructor
  · rintro ⟨v, hv⟩
    let F : φ.PreGNS →ₗ[ℂ] H :=
      (ContinuousLinearMap.apply ℂ H v).toLinearMap.comp
        (π.toAlgHom.toLinearMap.comp φ.ofPreGNS.toLinearMap)
    have hF (x y : φ.PreGNS) : ⟪F x, F y⟫_ℂ = ⟪x, y⟫_ℂ := by
      change ⟪π (φ.ofPreGNS x) v, π (φ.ofPreGNS y) v⟫_ℂ = _
      rw [φ.preGNS_inner_def, hv, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    refine ⟨F.isometryOfInner hF, ?_⟩
    intro a b
    change π (φ.ofPreGNS (φ.leftMulMapPreGNS a b)) v = π a (π (φ.ofPreGNS b) v)
    rw [PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS,
      map_mul, mul_apply_eq_comp]
  · rintro ⟨T, hT⟩
    refine ⟨T (φ.toPreGNS 1), ?_⟩
    intro a
    -- adapted from `exists_state_gns_eigenvector` in Green100.green_100.variants.operator_norm.R1.H3.R1.H2.lean
    have hmul : φ.leftMulMapPreGNS a (φ.toPreGNS 1) = φ.toPreGNS a := by
      apply φ.ofPreGNS.injective
      simp [PositiveLinearMap.leftMulMapPreGNS]
    rw [← hT a, hmul, T.inner_map_map]
    simp [PositiveLinearMap.preGNS_inner_def]
