import OMAStatements.S_mo_124832

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_124832.main := by
  intro C D E _ _ _ F _ _
  -- The left adjunction is adapted from `OMA.S_mo_49546.aux` in mo-49546.lean.
  refine ⟨⟨F.lanAdjunction C⟩, ⟨F.ranAdjunction C⟩, ?_, ?_⟩
  · intro H X
    exact ⟨F.leftKanExtensionObjIsoColimit H X⟩
  · intro H X
    exact ⟨F.ranObjObjIsoLimit H X⟩
