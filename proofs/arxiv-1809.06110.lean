import OMAStatements.S_arxiv_1809_06110

open OMA.S_arxiv_1809_06110

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110.main := by
  intro Q _ hTrace hScalar
  obtain ⟨c, hc⟩ := hScalar
  have entry (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hc
  have p2 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have h00 := entry 0 0
  have h11 := entry 1 1
  have h22 := entry 2 2
  norm_num [firstProjection, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Fin.sum_univ_three, p2] at h00 h11 h22
  simp [Matrix.trace, Fin.sum_univ_three] at hTrace
  have hc0 : c = 0 := by linarith
  rw [hc0] at entry
  ext i j
  have h := entry i j
  fin_cases i <;> fin_cases j <;>
    norm_num [firstProjection, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.sum_univ_three, p2] at h ⊢ <;>
    linarith only [h]
