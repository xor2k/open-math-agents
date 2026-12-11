import OMAStatements.S_mo_249616

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_249616.main := by
  intro X Y p i hp _ _ hY hi _
  have : IsIntegral X := hp.1
  have : IsSeparated p := hp.2.1
  have : LocallyOfFiniteType p := hp.2.2.1
  have : IsIntegral Y := hY
  have : IsClosedImmersion i := hi
  have : LocallyOfFinitePresentation (i ≫ p) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hd : Dense ((i ≫ p).smoothLocus : Set Y) :=
    Scheme.Hom.dense_smoothLocus_of_perfectField (i ≫ p)
  obtain ⟨y, hy⟩ := hd.nonempty
  have hZ : IsClosed (i '' ((i ≫ p).smoothLocus : Set Y)ᶜ) :=
    i.isClosedEmbedding.isClosedMap _ (i ≫ p).smoothLocus.isOpen.isClosed_compl
  let W : X.Opens := ⟨(i '' ((i ≫ p).smoothLocus : Set Y)ᶜ)ᶜ, hZ.isOpen_compl⟩
  have hiyW : i y ∈ W := by
    rintro ⟨y', hy', heq⟩
    exact hy' (i.isClosedEmbedding.injective heq ▸ hy)
  obtain ⟨_, ⟨U0, hU, rfl⟩, hiyU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hiyW W.isOpen
  let U : X.Opens := U0
  have hVU : i ⁻¹ᵁ U ≤ (i ≫ p).smoothLocus := by
    intro y' hy'U
    by_contra hy'nsm
    exact hUW hy'U ⟨y', hy'nsm, rfl⟩
  have : IsAffine U.toScheme := hU
  have : Nonempty U.toScheme := ⟨⟨i y, hiyU⟩⟩
  have : Nonempty (i ⁻¹ᵁ U).toScheme := ⟨⟨y, hiyU⟩⟩
  refine ⟨U.toScheme, U.ι, ?_, (i ⁻¹ᵁ U).toScheme, i ∣_ U, ?_, ?_⟩
  · refine ⟨isIntegral_of_isOpenImmersion U.ι, inferInstance, inferInstance, ⟨fun V _ _ => ?_⟩⟩
    rcases Set.eq_empty_or_nonempty V with hV | ⟨z, hz⟩
    · simp [hV]
    · have hVuniv : V = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun w => Subsingleton.elim z w ▸ hz
      rw [hVuniv, Set.preimage_univ]
      exact (inferInstance : CompactSpace U.toScheme).isCompact_univ
  · refine ⟨inferInstance, isIntegral_of_isOpenImmersion (i ⁻¹ᵁ U).ι, U, ?_, ?_, ?_, ?_⟩
    · exact U.isOpen.dense ⟨i y, hiyU⟩
    · rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
      have hrange : Set.range ((U.ι ∣_ U) ≫ U.ι) = Set.range U.ι := by
        rw [morphismRestrict_ι, Scheme.Opens.ι_preimage_self, Scheme.Hom.comp_base,
          TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
          TopologicalSpace.Opens.coe_top, Set.image_univ]
      obtain ⟨z, hz⟩ : U.ι x ∈ Set.range ((U.ι ∣_ U) ≫ U.ι) := by
        rw [hrange]
        exact Set.mem_range_self x
      rw [Scheme.Hom.comp_apply] at hz
      exact ⟨z, U.ι.isOpenEmbedding.injective hz⟩
    · exact (i ⁻¹ᵁ U).isOpen.dense ⟨y, hiyU⟩
    · have hrange : Set.range (i ∣_ U) = U.ι ⁻¹' (Set.range i ∩ (U : Set X)) := by
        rw [← Set.preimage_image_eq (Set.range (i ∣_ U)) U.ι.isOpenEmbedding.injective]
        congr 1
        rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base, morphismRestrict_ι,
          Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
        exact Set.inter_comm _ _ ▸ Set.image_preimage_eq_inter_range
      have hsub : U.ι ⁻¹' (Set.range i ∩ (U : Set X)) = U.ι ⁻¹' Set.range i := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, and_iff_left_iff_imp]
        intro _
        rw [← U.range_ι]
        exact Set.mem_range_self x
      have hcl : IsClosed (U.ι ⁻¹' Set.range i) :=
        i.isClosedEmbedding.isClosed_range.preimage U.ι.continuous
      rw [hrange, hsub, hcl.closure_eq, ← hsub]
  · have hcomp : (i ∣_ U) ≫ U.ι ≫ p = (i ⁻¹ᵁ U).ι ≫ (i ≫ p) := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    rw [hcomp, ← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    ext y'
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    exact hVU y'.2
