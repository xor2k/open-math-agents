import OMAStatements.S_mo_129909

open OMA.S_mo_129909 (detVec)

-- adapted from `gapQuotientCofactor_evaluation_sum_eq_zero` in Erdos1130.erdos_1130.parts.ii.lean
theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  constructor
  · -- The first-column cofactors are independent of the coordinate being evaluated.
    let cofactor (r : Fin (k + 1)) : R :=
      (-1 : R) ^ r.val * (Matrix.of fun a b : Fin k => v (r.succAbove a) (j b)).det
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨cofactor, ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detVec,
      Matrix.det_succ_column_zero, Matrix.of_apply, Matrix.submatrix, Fin.cons_zero,
      Fin.cons_succ, cofactor, mul_right_comm]
  · -- At a prescribed coordinate, the first column duplicates the corresponding column.
    intro l
    unfold detVec
    apply Matrix.det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
    intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
