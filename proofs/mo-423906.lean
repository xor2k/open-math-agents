import OMAStatements.S_mo_423906

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have htrace : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  refine ⟨htrace, ?_⟩
  rw [htrace]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X i j)
