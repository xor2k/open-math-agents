import OMAStatements.S_oeis_a275917

theorem OMA.solution : type_of% @OMA.S_oeis_a275917.main := by
  intro n hn
  interval_cases n <;> decide
