import OMAStatements.S_mo_262346

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  dsimp only
  let I : Matrix (Fin q) (Fin q) ℝ := 1
  -- Each column is the unit vector indexed by its block.
  let X : Matrix (Fin q) (Fin p) ℝ := I.submatrix id block
  have gram : I.submatrix block block = Xᴴ * X := by
    simpa [X, I, Matrix.conjTranspose_submatrix] using
      (Matrix.submatrix_mul_equiv I I block (Equiv.refl (Fin q)) block).symm
  refine ⟨gram ▸ Matrix.posSemidef_conjTranspose_mul_self X, ?_, ?_, ?_⟩
  · change (I.submatrix block block).rank ≤ q
    rw [gram]
    exact (Matrix.rank_mul_le_left Xᴴ X).trans (Matrix.rank_le_width Xᴴ)
  · intro i
    exact Matrix.one_apply_eq (block i)
  · intro i j hij
    exact Matrix.one_apply_ne hij
