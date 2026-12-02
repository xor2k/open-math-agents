import OMAStatements.S_mo_43580

theorem OMA.solution : type_of% @OMA.S_mo_43580.main :=
  fun n => ArithmeticFunction.vonMangoldt_sum (n := n)
