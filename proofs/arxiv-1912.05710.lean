import OMAStatements.S_arxiv_1912_05710

open OMA.S_arxiv_1912_05710

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  have normalized_eq (M : Matrix (Fin n) (Fin n) ℚ) (z : ℚ) :
      normalized M z = (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + M := by
    change (z + z⁻¹) • (1 : Matrix (Fin n) (Fin n) ℚ) - ((2 : ℚ) • 1 - M) =
      (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + M
    rw [sub_smul]
    abel
  have normalized_one (M : Matrix (Fin n) (Fin n) ℚ) : normalized M 1 = M := by
    norm_num [normalized_eq]
  have move_diagonal (M : Matrix (Fin n) (Fin n) ℚ)
      (hM : (M * Matrix.diagonal d).IsSymm) (z : ℚ) :
      Matrix.diagonal d * (normalized M z).transpose =
        normalized M z * Matrix.diagonal d := by
    have hMD : Matrix.diagonal d * M.transpose = M * Matrix.diagonal d := by
      simpa only [Matrix.transpose_mul, Matrix.diagonal_transpose] using hM.eq
    simp only [normalized_eq, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, one_mul, hMD]
  have symplectic_iff (z : ℚ) :
      (normalized A z * Matrix.diagonal d * (normalized B z).transpose =
        normalized B z * Matrix.diagonal d * (normalized A z).transpose) ↔
      ((normalized A z * normalized B z) * Matrix.diagonal d =
        (normalized B z * normalized A z) * Matrix.diagonal d) := by
    simp only [mul_assoc, move_diagonal A hA z, move_diagonal B hB z]
  constructor
  · rintro ⟨hsymp, hsupport⟩
    refine ⟨?_, hsupport⟩
    have h := (symplectic_iff 1).mp (hsymp 1 one_ne_zero)
    rw [normalized_one A, normalized_one B] at h
    apply Matrix.ext
    intro i j
    apply mul_right_cancel₀ (ne_of_gt (hd j))
    simpa only [Matrix.mul_diagonal] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i j) h
  · rintro ⟨hAB, hsupport⟩
    refine ⟨?_, hsupport⟩
    intro z _
    apply (symplectic_iff z).mpr
    have h : normalized A z * normalized B z = normalized B z * normalized A z := by
      simp only [normalized_eq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, hAB] <;> abel
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M * Matrix.diagonal d) h
