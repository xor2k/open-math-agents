import OMAStatements.S_mo_67489

open OMA.S_mo_67489

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y meets same
  let πY := Quotient.mk (MulAction.orbitRel H Y)
  let πX := Quotient.mk (MulAction.orbitRel G X)
  have qY : Topology.IsQuotientMap πY := isQuotientMap_quotient_mk'
  have factor : shrinkMap H Y ∘ πY = πX ∘ Subtype.val := rfl
  have continuousMap : Continuous (shrinkMap H Y) := by
    rw [qY.continuous_iff, factor]
    exact continuous_quot_mk.comp continuous_subtype_val
  have bijectiveMap : Function.Bijective (shrinkMap H Y) := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro y z h
      change πX (y : X) = πX (z : X) at h
      exact Quotient.sound (MulAction.orbitRel_apply.mpr
        (same y z (MulAction.orbitRel_apply.mp (Quotient.exact h))))
    · intro a
      refine Quotient.inductionOn a ?_
      intro x
      obtain ⟨y, hy⟩ := meets x
      exact ⟨πY y, (Quotient.sound (MulAction.orbitRel_apply.mpr hy)).symm⟩
  refine ⟨continuousMap, bijectiveMap, ?_⟩
  let e := Equiv.ofBijective (shrinkMap H Y) bijectiveMap
  rintro (hOpen | ⟨hCompact, hHausdorff⟩)
  · have openMap : IsOpenMap (shrinkMap H Y) := by
      apply IsOpenMap.of_comp qY.continuous qY.surjective
      rw [factor]
      exact (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap.comp
        hOpen.isOpenEmbedding_subtypeVal.isOpenMap
    exact ⟨e.toHomeomorphOfContinuousOpen continuousMap openMap, rfl⟩
  · let : CompactSpace Y := isCompact_iff_compactSpace.mp hCompact
    let : T2Space (Quotient (MulAction.orbitRel G X)) := hHausdorff
    exact ⟨e.toHomeomorphOfContinuousClosed continuousMap continuousMap.isClosedMap, rfl⟩
