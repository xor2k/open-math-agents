import OMAStatements.S_mo_41808

open Matrix Unitary

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM h U D X S
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal h.eigenvalues *
      (star U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [conjStarAlgAut_apply] using h.spectral_theorem
  have hDD : D * D = diagonal h.eigenvalues := by
    dsimp [D]
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
  have hstarU : (star U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    simp [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [X]
    rw [transpose_mul, diagonal_transpose, ← hstarU, Matrix.mul_assoc, ← Matrix.mul_assoc D D,
      hDD, ← Matrix.mul_assoc]
    exact hspec.symm
  · dsimp [S, X]
    have hD : D.PosSemidef := PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
    exact hD.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
  · dsimp [S, X]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ))
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * D * ((star U : Matrix (Fin n) (Fin n) ℝ) *
          (U : Matrix (Fin n) (Fin n) ℝ)) * D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * D * 1 * D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Unitary.coe_star_mul_self]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = M := by
          rw [hDD, ← hspec]
