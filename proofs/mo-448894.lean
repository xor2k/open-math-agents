import OMAStatements.S_mo_448894

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_448894.main := by
  intro J K C _ _ _ _ _ _ _ F
  constructor
  · refine ⟨colimitLimitToLimitColimit F, ι_colimitLimitToLimitColimit_π F, ?_⟩
    intro f hf
    apply colimit.hom_ext
    intro k
    apply limit.hom_ext
    intro j
    rw [Category.assoc, Category.assoc, hf j k, ι_colimitLimitToLimitColimit_π]
  · exact ⟨colimitFlipCompColimIsoColimitCompColim (curry.obj F),
      colimitFlipCompColimIsoColimitCompColim_ι_ι_hom (curry.obj F)⟩
