import OMAStatements.S_mo_352333

open CategoryTheory AlgebraicGeometry Opposite

-- As in Denis Nardin's MathOverflow comment, the left adjoint postcomposes
-- the structure morphism with the map on spectra.
theorem OMA.solution : type_of% @OMA.S_mo_352333.main := by
  intro R S φ
  exact ⟨Over.mapPullbackAdj (Scheme.Spec.map φ.op)⟩
