import OMAStatements.S_mo_188329

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B _ _ _ s hs h
    -- Clear denominators in the local generators and patch using the unit ideal.
    exact Algebra.FiniteType.of_span_eq_top_target s hs (fun r hr => h ⟨r, hr⟩)
  · intro A B _ _ _ s hs h
    have hType : Algebra.FiniteType A B :=
      Algebra.FiniteType.of_span_eq_top_target s hs (fun r hr => by
        have := h ⟨r, hr⟩
        infer_instance)
    -- The finite subcover embeds B into a finite A-algebra, giving integrality.
    obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    have (r : t) : Module.Finite A (Localization.Away r.val) :=
      h ⟨r.val, hts r.property⟩
    let P := Π r : t, Localization.Away r.val
    have : Module.Finite A P := inferInstance
    refine Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨?_, hType⟩
    exact Algebra.IsIntegral.of_injective (IsScalarTower.toAlgHom A B P)
      (Localization.algebraMap_injective_of_span_eq_top (t : Set B) ht)
  · intro B _ s hs
    constructor
    · intro h
      obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
      exact AlgebraicGeometry.isNoetherianRing_of_away t ht (fun r => h ⟨r, hts r.property⟩)
    · intro h
      exact isReduced_of_injective (algebraMap B (Π r : s, Localization.Away r.val))
        (Localization.algebraMap_injective_of_span_eq_top s hs)
  · intro B C D _ _ _ _ _ f g
    exact isReduced_of_injective (OMA.S_mo_188329.ringPullback f g).subtype Subtype.val_injective
