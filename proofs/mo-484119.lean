import OMAStatements.S_mo_484119

open CategoryTheory CategoryTheory.Limits OMA.S_mo_484119

theorem OMA.solution : type_of% @OMA.S_mo_484119.main := by
  intro C _ D _ hC _ S T _ _ F m _ _ _
  obtain ⟨κ, hκ, hPresentable⟩ := hC.exists_cardinal
  have := hPresentable.toHasColimitsOfSize
  have : HasColimitsOfShape WalkingReflexivePair C :=
    HasColimitsOfShape.of_small C WalkingReflexivePair
  have : PreservesColimitsOfShape WalkingReflexivePair (m.algebraFunctor ⋙ Monad.forget T) := by
    change PreservesColimitsOfShape WalkingReflexivePair (Monad.forget S ⋙ F)
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves m.algebraFunctor (Monad.forget T)
