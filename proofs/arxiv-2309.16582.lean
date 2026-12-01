import OMAStatements.S_arxiv_2309_16582

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16582.main := by
  intro D B _ _ _ F L R leftAdj rightAdj _ _ _ _ t E k
  constructor
  · rw [t.isLE_iff_orthogonal k (k + 1) rfl]
    constructor
    · intro h C hC f
      obtain ⟨g, rfl⟩ := (leftAdj.homEquiv E C).surjective f
      rw [h C g hC, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    · intro h C f hC
      apply (leftAdj.homEquiv E C).injective
      rw [h C hC ((leftAdj.homEquiv E C) f), Adjunction.homEquiv_unit,
        Functor.map_zero, comp_zero]
  · rw [t.isGE_iff_orthogonal (k - 1) k (sub_add_cancel k 1)]
    constructor
    · intro h C hC f
      obtain ⟨g, rfl⟩ := (rightAdj.homEquiv C E).symm.surjective f
      rw [h C g hC, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
    · intro h C f hC
      apply (rightAdj.homEquiv C E).symm.injective
      rw [h C hC ((rightAdj.homEquiv C E).symm f), Adjunction.homEquiv_counit,
        Functor.map_zero, zero_comp]
