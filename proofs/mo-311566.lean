import OMAStatements.S_mo_311566

theorem OMA.solution : type_of% @OMA.S_mo_311566.main :=
  fun n k => MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k
