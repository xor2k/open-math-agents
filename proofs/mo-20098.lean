import OMAStatements.S_mo_20098

theorem OMA.solution : type_of% @OMA.S_mo_20098.main := by
  intro n d F
  constructor
  · intro hErase G
    refine G.strongInductionOn ?_
    intro G ih hG H hHG
    by_cases hGH : G ⊆ H
    · rw [Finset.Subset.antisymm hHG hGH]
      exact hG
    · obtain ⟨e, heG, heH⟩ := Finset.not_subset.mp hGH
      exact ih (G.erase e) (Finset.erase_ssubset heG) (hErase G hG e heG) H
        (Finset.subset_erase.mpr ⟨hHG, heH⟩)
  · intro hSubset G hG e _
    exact hSubset G hG (G.erase e) (Finset.erase_subset e G)
