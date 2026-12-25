import OMAStatements.S_mo_89799

open OMA.S_mo_89799
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_89799.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro v
    simp only [normG2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s1,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.head_cons, Matrix.head_fin_const]
    ring
  · intro v
    simp only [normG2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.head_cons, Matrix.head_fin_const]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · intro h
    have := congr_fun (congr_fun h 0) 1
    revert this; decide
  · intro h
    have := congr_fun (congr_fun h 0) 0
    revert this; decide
  · intro q
    simp only [Matrix.det_fin_two, coxeterG2, s1, s2, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.head_cons, Matrix.head_fin_const,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero, zero_add]
    ring
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro q
    refine ⟨by ring, ?_⟩
    exact ⟨q ^ 6 * (q - 1) ^ 2 * (q + 1) ^ 2 * (q ^ 2 + q + 1), by ring⟩
