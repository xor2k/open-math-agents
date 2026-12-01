import OMAStatements.S_mo_119906

private theorem sameBallTreeOrbitByTranslation (K : Type*) [NormedAddCommGroup K]
    (x y : K) : OMA.S_mo_119906.SameBallTreeOrbit K x y := by
  let e := IsometryEquiv.addRight (y - x)
  refine ⟨e.toEquiv, ?_, ?_, ?_⟩
  · change x + (y - x) = y
    rw [add_comm, sub_add_cancel]
  · intro c r
    exact e.image_closedBall c r
  · intro A B
    exact Set.image_subset_image_iff e.injective

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  refine ⟨sameBallTreeOrbitByTranslation, ?_⟩
  intro p _ x y _ _
  exact sameBallTreeOrbitByTranslation (PadicComplex p) x y
