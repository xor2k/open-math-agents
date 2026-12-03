import OMAStatements.S_mo_301361

open OMA.S_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  constructor
  · rw [Matrix.det_fin_one, Matrix.mul_apply]
    norm_num [Matrix.transpose_apply, boundary, Fin.sum_univ_succ] <;> decide
  · decide
