import OMAStatements.S_mo_86981

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, ← not_iff_not, not_not,
      linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro C
    rw [Matrix.det_mul, abs_mul, Matrix.det_blockDiagonal, Finset.abs_prod]
  · intro U hU
    rw [Matrix.det_mul, abs_mul, show U.map (Int.castRingHom ℝ) =
      (Int.castRingHom ℝ).mapMatrix U from rfl, ← RingHom.map_det]
    have h1 : |(Int.castRingHom ℝ) U.det| = 1 := by
      rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
    rw [h1, one_mul]
