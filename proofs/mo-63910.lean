import OMAStatements.S_mo_63910

open Module

theorem OMA.solution : type_of% @OMA.S_mo_63910.main := by
  intro R M _ _ _ _ _
  constructor
  · intro h
    have : FinitePresentation R (Dual R M) := finitePresentation_of_finite R _
    have : Projective R (Dual R M) := Flat.projective_of_finitePresentation
    infer_instance
  · intro h
    have : FinitePresentation R (Dual R (Dual R M)) := finitePresentation_of_finite R _
    have : Projective R (Dual R (Dual R M)) := Flat.projective_of_finitePresentation
    exact Flat.of_retract (Dual.eval R (Dual R M)) (Dual.eval R M).dualMap
      (LinearMap.ext fun f => LinearMap.ext fun x => rfl)
