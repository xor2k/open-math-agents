import OMAStatements.S_mo_247606

open CategoryTheory CategoryTheory.Limits SSet

theorem OMA.solution : type_of% @OMA.S_mo_247606.main := by
  refine ⟨⟨nerveAdjunction⟩, ⟨nerveFunctor.fullyfaithful⟩,
    nerveAdjunction.rightAdjoint_preservesLimits, ?_⟩
  rintro C D _ _ L R ⟨adj⟩
  exact adj.rightAdjoint_preservesLimits
