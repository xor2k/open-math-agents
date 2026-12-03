import OMAStatements.S_arxiv_2010_12058

open OMA.S_arxiv_2010_12058

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_12058.main := by
  intro n s X Y Z _ _ _ hadd horth
  have horth' : Z.transpose * Y = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg (fun M : Matrix (Fin s) (Fin s) ℝ => M.transpose) horth
  have hgram : X.transpose * X = Y.transpose * Y + Z.transpose * Z := by
    simp only [hadd, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
      horth, horth', add_zero, zero_add]
  refine ⟨hgram, ?_⟩
  intro Q U V R S T hQR hUS hVT hQ hU hV _ _ _
  have gram_factor (A P : Matrix (Fin n) (Fin s) ℝ)
      (B : Matrix (Fin s) (Fin s) ℝ) (hA : A = P * B)
      (hP : P.transpose * P = 1) :
      A.transpose * A = B.transpose * B := by
    calc
      A.transpose * A = (B.transpose * P.transpose) * (P * B) := by
        rw [hA, Matrix.transpose_mul]
      _ = B.transpose * ((P.transpose * P) * B) := by
        simp only [Matrix.mul_assoc]
      _ = B.transpose * B := by
        rw [hP, one_mul]
  simpa only [gram_factor X Q R hQR hQ, gram_factor Y U S hUS hU,
    gram_factor Z V T hVT hV] using hgram
