import OMAStatements.S_mo_188049

open OMA.S_mo_188049

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    nlinarith only [Real.sin_sq_add_cos_sq a]
