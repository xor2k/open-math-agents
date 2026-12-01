import OMAStatements.S_mo_4120

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  refine ⟨Scheme.Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := B) hf)).op, ?_⟩
  rw [← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp,
    IsLocalization.lift_comp]
