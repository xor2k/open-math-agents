import OMAStatements.S_mo_372590

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hB⟩
    let b : M ≃ₗ[R] Module.Dual R M := LinearEquiv.ofBijective B hB
    exact ⟨b.rTensor M ≪≫ₗ Module.Invertible.linearEquiv R M⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Module.Invertible.bijective_curry e⟩
    intro x y
    rw [TensorProduct.curry_apply, TensorProduct.curry_apply,
      Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y)]
