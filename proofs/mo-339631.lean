import OMAStatements.S_mo_339631

open OMA.S_mo_339631

theorem OMA.solution : type_of% @OMA.S_mo_339631.main := by
  intro X Y _ _ _ _ hX _ e
  obtain ⟨K, ⟨h⟩⟩ := hX
  have hSubdivision : IsSubdivision K.complex K.complex :=
    ⟨rfl, fun s hs => ⟨s, hs, fun _ hx => hx⟩⟩
  exact ⟨K, K.complex, K.complex, ⟨h⟩, ⟨h.trans e⟩, hSubdivision, hSubdivision⟩
