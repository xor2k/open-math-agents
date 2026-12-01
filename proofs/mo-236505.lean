import OMAStatements.S_mo_236505

open OMA.S_mo_236505

-- The first density places both indices in the inner pair or both in the outer pair.
private noncomputable def distanceDensity : Fin 4 → Fin 4 → ℝ :=
  !![1 / 8, 0,     0,     1 / 8;
     0,     1 / 8, 1 / 8, 0;
     0,     1 / 8, 1 / 8, 0;
     1 / 8, 0,     0,     1 / 8]

-- The second density aligns the signs in the two outer rows.
private noncomputable def signDensity : Fin 4 → Fin 4 → ℝ :=
  !![1 / 8,  1 / 8,  0,      0;
     1 / 16, 1 / 16, 1 / 16, 1 / 16;
     1 / 16, 1 / 16, 1 / 16, 1 / 16;
     0,      0,      1 / 8,  1 / 8]

private noncomputable def distanceLaw : JointHistogram where
  density := distanceDensity
  nonnegative i j := by
    fin_cases i <;> fin_cases j <;> norm_num [distanceDensity]
  x_uniform i := by
    fin_cases i <;>
      norm_num [distanceDensity, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  y_uniform j := by
    fin_cases j <;>
      norm_num [distanceDensity, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

private noncomputable def signLaw : JointHistogram where
  density := signDensity
  nonnegative i j := by
    fin_cases i <;> fin_cases j <;> norm_num [signDensity]
  x_uniform i := by
    fin_cases i <;>
      norm_num [signDensity, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  y_uniform j := by
    fin_cases j <;>
      norm_num [signDensity, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  have hp_corr : correlation distanceLaw = 0 := by
    norm_num [correlation, distanceLaw, distanceDensity, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hq_corr : correlation signLaw = 9 / 16 := by
    norm_num [correlation, signLaw, signDensity, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hp_mi : mutualInformation distanceLaw = Real.log 2 := by
    norm_num [mutualInformation, distanceLaw, distanceDensity, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  have hq_mi : mutualInformation signLaw = Real.log 2 / 2 := by
    norm_num [mutualInformation, signLaw, signDensity, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
    ring
  refine ⟨distanceLaw, signLaw, ?_⟩
  rw [hp_corr, hq_corr, hp_mi, hq_mi]
  refine ⟨le_rfl, by norm_num, ?_⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith
