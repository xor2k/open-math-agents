import OMAStatements.S_mo_4120

open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  refine ⟨Scheme.Spec.map (CommRingCat.ofHom (IsLocalization.lift hf)).op, ?_⟩
  rw [← Functor.map_comp, ← op_comp]
  congr 2
  ext x
  simp [IsLocalization.lift_eq]
