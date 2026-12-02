import OMAStatements.S_mo_460923

open Matrix OMA.S_mo_460923

private theorem diagonal_roots (a b : ℝ) :
    (Matrix.diagonal ![a, b]).charpoly.roots = ({a} : Multiset ℝ) + {b} := by
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
    (Polynomial.X_sub_C_ne_zero b)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-- A conjugate of a quarter-turn fixes a positive definite form but moves the identity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : Mat 2 := !![0, 2; -(1 / 2), 0]
  let M : Mat 2 := Matrix.diagonal ![2, 1 / 2]
  have hA : A.det = 1 := by
    norm_num [A, Matrix.det_fin_two]
  have hdet : M.det = 1 := by
    norm_num [M, Matrix.det_diagonal, Fin.prod_univ_two]
  have hpos : M.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hfix : A * M * A.transpose = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, M, Matrix.diagonal_vec2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have hmove : A * A.transpose = Matrix.diagonal ![4, 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.diagonal_vec2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (hdet ▸ isUnit_one)
  have hzero : distance M (A * M * A.transpose) = 0 := by
    have hid : (1 : Mat 2).charpoly.roots = ({1} : Multiset ℝ) + {1} := by
      simpa only [Matrix.diagonal_vec2, ← Matrix.one_fin_two] using diagonal_roots 1 1
    simp [hfix, distance, hinv, hid]
  have hpositive : 0 < distance 1 (A * 1 * A.transpose) := by
    rw [distance, mul_one, inv_one, one_mul, hmove, diagonal_roots]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
    have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    exact div_pos (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hlog _) (sq_nonneg _)))
      (by norm_num)
  exact (not_le_of_gt hpositive) (hzero ▸ h 2 A M hA ⟨hpos, hdet⟩)
