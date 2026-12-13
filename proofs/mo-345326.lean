import OMAStatements.S_mo_345326
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

theorem OMA.solution : type_of% @OMA.S_mo_345326.main := by
  intro k A _ _ _ ε I I2
  constructor
  · exact RingHom.ker_isMaximal_of_surjective ε.toRingHom fun x =>
      ⟨algebraMap k A x, ε.commutes x⟩
  · exact I2.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr I2.mkQ_surjective)
