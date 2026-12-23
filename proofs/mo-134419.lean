import OMAStatements.S_mo_134419

theorem OMA.solution : type_of% @OMA.S_mo_134419.main := by
  intro k₀ k R B _ _ _ _ _ _ τ σ d j A u v ω s t h c hv hc hu ht hs y
  have hi : Function.Injective (σ.mapMatrix A).mulVec := by
    intro x z hx
    apply hs
    apply smul_right_injective B (pow_ne_zero j hc)
    exact (ht x).symm.trans ((congrArg t hx).trans (ht z))
  have ha : A.det ≠ 0 := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, ← RingHom.map_det] at hi
    exact fun e => hi (by rw [e, map_zero])
  have hk : IsUnit (τ.mapMatrix A) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.map_det]
    exact fun e => ha (τ.injective (e.trans (map_zero τ).symm))
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hk y
  refine ⟨x, (hu x).symm.trans (congrArg v hx), ?_⟩
  intro z hz
  apply Matrix.mulVec_injective_iff_isUnit.mpr hk
  apply hv
  rw [hu, hx, hz]
