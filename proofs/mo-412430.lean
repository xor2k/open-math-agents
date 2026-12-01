import OMAStatements.S_mo_412430

open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_412430.main := by
  intro A H K _ _ _ _ _ _ _ φ κ V h
  refine ⟨κ.toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A), ?_, ?_⟩
  · apply V.isometry_iff_adjoint_comp_self.mpr
    simpa [Unitization.inl_one, ContinuousLinearMap.one_def] using h 0 1
  · intro a
    change V.adjoint ∘L κ (Unitization.inr a) ∘L V = φ a
    simpa using h a 0
