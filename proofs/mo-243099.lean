import OMAStatements.S_mo_243099

open Matrix OMA.S_mo_243099

theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let d : Fin 2 → ℝ := ![1, -1]
  let a : Fin 2 → ℝ := ![-1, 1]
  let X : Mat := !![0, 1; 1, 0]
  refine ⟨diagonal d, diagonal a, X, ?_, isSymm_diagonal a, ?_, ?_, ?_⟩
  · intro i j hij
    exact diagonal_apply_ne _ hij
  · norm_num [X, det_fin_two_of, isUnit_iff_ne_zero]
  · have hXX : X * X = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rw [Matrix.inv_eq_left_inv hXX]
    ext i j
    simp only [mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> norm_num [d, a, X]
  · rintro ⟨H, hH⟩
    simp only [inv_one, one_mul, mul_one] at hH
    have h00 := congrArg (fun M : Mat => M 0 0) hH
    norm_num [Matrix.sub_apply, Matrix.neg_apply, mul_diagonal, diagonal_mul,
      Matrix.one_apply, d, a] at h00
