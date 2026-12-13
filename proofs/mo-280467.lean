import OMAStatements.S_mo_280467
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg a))
