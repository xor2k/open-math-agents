import OMAStatements.S_mo_315407

theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  refine ⟨fun {_ _} _ _ _ _ => SymmetricAlgebra.lift.symm, ?_, ?_⟩
  · intros
    rfl
  · intro M M' A _ _ _ _ _ _ f g
    ext x
    exact congrArg f (SymmetricAlgebra.lift_ι_apply ((SymmetricAlgebra.ι k M).comp g) x)
