import OMAStatements.S_mo_23884

open OMA.S_mo_23884

theorem OMA.solution : type_of% @OMA.S_mo_23884.main := by
  intro P L _ _ W F hF
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply le_sInf
    rintro _ ⟨z, hyz, rfl⟩
    exact sInf_le ⟨z, hxy.trans hyz, rfl⟩
  · intro x
    exact sInf_le ⟨x, Relation.ReflTransGen.refl, rfl⟩
  · intro G hG hGW hGF x
    apply le_sInf
    rintro _ ⟨y, hxy, rfl⟩
    apply le_trans _ (hGF y)
    induction hxy with
    | refl => exact le_rfl
    | tail _ hyz ih =>
      apply le_trans ih
      unfold Step at hyz
      rcases hyz with h | h
      · exact hG h
      · exact (hGW _ _ h).ge
