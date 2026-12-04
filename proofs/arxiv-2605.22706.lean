import OMAStatements.S_arxiv_2605_22706

open OMA.S_arxiv_2605_22706

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22706.main := by
  rintro ⟨a, b, c, h⟩
  have h₀ := congrFun h (0 : Fin 4)
  have h₁ := congrFun h (1 : Fin 4)
  have h₂ := congrFun h (2 : Fin 4)
  norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at h₀ h₁ h₂
  have ha : 2 * a = -21 := by linarith
  omega
