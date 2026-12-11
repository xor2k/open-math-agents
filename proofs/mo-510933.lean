import OMAStatements.S_mo_510933

theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  refine ⟨3, 5, by decide, by decide, ![14068, 6237, 5027], ![14132, 220], ?_⟩
  unfold OMA.S_mo_510933.NontrivialSolution
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide
  · first
    | decide
    | norm_num [Fin.sum_univ_succ]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i i'
    fin_cases i <;> fin_cases i' <;> decide
  · intro j j'
    fin_cases j <;> fin_cases j' <;> decide
