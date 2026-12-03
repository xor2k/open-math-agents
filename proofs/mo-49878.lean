import OMAStatements.S_mo_49878

open OMA.S_mo_49878

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Pi.single_apply]
    fin_cases i <;> first
      | decide +kernel
      | norm_num [Am, Nat.choose] <;> decide +kernel
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Pi.single_apply]
    fin_cases i <;> first
      | decide +kernel
      | norm_num [Bm, Nat.choose] <;> decide +kernel
  · intro i
    fin_cases i <;> first
      | decide +kernel
      | norm_num [Nat.factorial] <;> decide +kernel
