import OMAStatements.S_arxiv_2610_12169

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12169.main := by
  intro r A B U V factors d _ _ _ hSmith hAB
  have hcomm : Commute (Matrix.diagonal (fun _ : Fin (r + 1) => d)) U.inv :=
    Matrix.scalar_commute d (fun x => mul_comm d x) U.inv
  have hprod : Matrix.diagonal factors * (V.inv * B * U.inv) =
      Matrix.diagonal (fun _ => d) := by
    calc
      _ = U.val * (A * B) * U.inv := by
        rw [← hSmith]
        simp only [mul_assoc]
        rw [← mul_assoc V.val V.inv, V.val_inv, one_mul]
      _ = _ := by rw [hAB, mul_assoc, hcomm.eq, ← mul_assoc, U.val_inv, one_mul]
  refine ⟨(V.inv * B * U.inv) 0 0, ?_⟩
  have hentry := congrArg (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ => M 0 0) hprod
  simpa only [Matrix.diagonal_mul, Matrix.diagonal_apply_eq] using hentry.symm
