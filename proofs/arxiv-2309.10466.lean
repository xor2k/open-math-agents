import OMAStatements.S_arxiv_2309_10466

open ContinuousMap OMA.S_arxiv_2309_10466

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466.main := by
  constructor
  · refine ⟨{
      toFun := ContinuousMap.const PUnit 1
      invFun := ContinuousMap.const unitInterval PUnit.unit
      left_inv := ?_
      right_inv := ?_ }, fun _ => rfl⟩
    · have h : (ContinuousMap.const unitInterval PUnit.unit).comp
          (ContinuousMap.const PUnit (1 : unitInterval)) = ContinuousMap.id PUnit := by
        exact Subsingleton.elim _ _
      rw [h]
    · exact ⟨{
        toFun := fun p => Set.Icc.convexComb 1 p.2 p.1
        continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk (continuous_snd.prodMk continuous_fst))
        map_zero_left := Set.Icc.convexComb_zero 1
        map_one_left := Set.Icc.convexComb_one 1 }⟩
  · have hRange : edgeBoundary.range = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      apply LinearMap.ext
      intro x
      rw [Subsingleton.elim x (0 : PUnit), edgeBoundary.map_zero, LinearMap.zero_apply]
    let e : IntervalH0 ≃ₗ[ℤ] ℤ :=
      (edgeBoundary.range.quotEquivOfEqBot hRange).trans LinearEquiv.prodUnique
    refine ⟨⟨e⟩, ?_⟩
    intro hSurj
    obtain ⟨x, hx⟩ := hSurj (e.symm 1)
    rw [Subsingleton.elim x (0 : PUnit), map_zero] at hx
    simpa using congrArg e hx
