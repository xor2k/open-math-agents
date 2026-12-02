import OMAStatements.S_mo_291886

open OMA.S_mo_291886

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have sound : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨⟨a, b, hab, heq⟩, hEdges, hLift⟩ := hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨by
          rintro x y ⟨u, v, huv, hu, hv⟩
          exact ⟨v, u, huv.symm, hv, hu⟩⟩
        loopless := ⟨by
          rintro x ⟨u, v, huv, hu, hv⟩
          exact hEdges u v huv (hu.trans hv.symm)⟩ }
    refine ⟨C, fun _ _ => Iff.rfl, ⟨?_, ?_, ?_⟩, fun hinj => hab (hinj heq)⟩
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro u v huv
      exact ⟨u, v, huv, rfl, rfl⟩
    · intro u y huy
      obtain ⟨w, huw, hw, hUnique⟩ := hLift u y.val huy
      exact ⟨w, huw, Subtype.ext hw, fun t hut ht => hUnique t hut (congrArg Subtype.val ht)⟩
  refine ⟨sound, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, _, hCover, hNoninj⟩ := sound f hf
    exact ⟨Set.range f, C, _, hCover, fun hinj => hNoninj (fun _ _ h => hinj (Subtype.ext h))⟩
  · rintro ⟨V, C, f, ⟨hSurj, hEdges, hLift⟩, hNoninj⟩
    obtain ⟨sectionMap, hSection⟩ := hSurj.hasRightInverse
    have hInjective := hSection.injective
    refine ⟨sectionMap ∘ f, ?_⟩
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp hNoninj
    refine ⟨⟨a, b, hab, congrArg sectionMap heq⟩, ?_, ?_⟩
    · intro u v huv he
      exact (hEdges u v huv).ne (hInjective he)
    · rintro u y ⟨v, z, hvz, hv, hz⟩
      have hv' : f v = f u := hInjective hv
      have hy : C.Adj (f u) (f z) := by
        rw [← hv']
        exact hEdges v z hvz
      obtain ⟨w, huw, hw, hUnique⟩ := hLift u (f z) hy
      refine ⟨w, huw, (congrArg sectionMap hw).trans hz, ?_⟩
      intro t hut ht
      exact hUnique t hut (hInjective (ht.trans hz.symm))
