import OMAStatements.S_mo_397290

theorem OMA.solution : type_of% @OMA.S_mo_397290.main := by
  constructor
  · intro X I U s t hts hs
    change (⋂ i ∈ s, U i).Nonempty at hs
    change (⋂ i ∈ t, U i).Nonempty
    obtain ⟨x, hx⟩ := hs
    refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    exact Set.mem_iInter₂.mp hx i (hts hi)
  · intro X I J inst U V r hr s hs
    change (⋂ j ∈ s, V j).Nonempty at hs
    change (⋂ i ∈ s.image r, U i).Nonempty
    obtain ⟨x, hx⟩ := hs
    refine ⟨x, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hr j (Set.mem_iInter₂.mp hx j hj)
