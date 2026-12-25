import OMAStatements.S_mo_67586

theorem OMA.solution : type_of% @OMA.S_mo_67586.main := by
  intro A B hA hB
  subst A
  subst B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    revert this
    decide
  · intro h
    have := congrFun (congrFun h 1) 0
    revert this
    decide
  all_goals try
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  intro h
  have := congrFun (congrFun h 0) 0
  revert this
  decide
