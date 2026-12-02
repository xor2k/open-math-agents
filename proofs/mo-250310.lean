import OMAStatements.S_mo_250310

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hr H α W
  have hW : W = H * Matrix.diagonal α * H.conjTranspose := by
    ext j k
    rw [Matrix.mul_apply]
    simp only [W, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hr
  refine ⟨hW, ?_, ?_⟩
  · rw [hW, Matrix.mul_assoc]
    simpa only [Fintype.card_fin, Matrix.mul_assoc] using
      Matrix.charpoly_mul_comm_of_le H (Matrix.diagonal α * H.conjTranspose) hcard
  · simpa only [Fintype.card_fin] using
      Matrix.charpoly_mul_comm_of_le H H.conjTranspose hcard
