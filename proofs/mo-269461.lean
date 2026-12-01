import OMAStatements.S_mo_269461

open AlgebraicGeometry CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  let cover := X.affineCover.finiteSubcover
  let f : (∐ cover.X) ⟶ X := Sigma.desc cover.f
  refine ⟨_, inferInstance, f ≫ p, f, rfl, ⟨?_⟩⟩
  apply Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset ?_)
  rw [← cover.iUnion_range]
  apply Set.iUnion_subset
  intro i
  rw [← Sigma.ι_desc cover.f i]
  exact Set.range_comp_subset_range (Sigma.ι cover.X i) f
