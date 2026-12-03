import OMAStatements.S_mo_365106

open OMA.S_mo_365106

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp only
  refine ⟨?_, ?nonzero, ?_, ?_, ?_, ?_⟩
  case nonzero =>
    intro h
    have hEntry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M 3 0) h
    revert hEntry
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;> decide
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;> decide
