import OMAStatements.S_arxiv_2407_17965

open OMA.S_arxiv_2407_17965

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  have subsetHull : S ⊆ hull S :=
    Set.subset_sInter fun _ hT => hT.1
  constructor
  · rintro ⟨m, hm, unique⟩
    -- Every element of the finite set lies below a maximal element.
    have hS : S ⊆ Set.Iic m := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := S.toFinite.exists_le_maximal hx
      exact unique y hy ▸ hxy
    have hHull : hull S ⊆ Set.Iic m :=
      Set.sInter_subset_of_mem ⟨hS, Set.ordConnected_Iic⟩
    have greatest : IsGreatest (hull S) m := ⟨subsetHull hm.prop, hHull⟩
    exact ⟨m, greatest.maximal, fun _ hx => greatest.maximal_iff.mp hx⟩
  · rintro ⟨m, hm, unique⟩
    have hS : S ⊆ Set.Ici m := by
      intro x hx
      obtain ⟨y, hyx, hy⟩ := S.toFinite.exists_le_minimal hx
      exact unique y hy ▸ hyx
    have hHull : hull S ⊆ Set.Ici m :=
      Set.sInter_subset_of_mem ⟨hS, Set.ordConnected_Ici⟩
    have least : IsLeast (hull S) m := ⟨subsetHull hm.prop, hHull⟩
    exact ⟨m, least.minimal, fun _ hx => least.minimal_iff.mp hx⟩
