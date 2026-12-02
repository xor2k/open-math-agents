import OMAStatements.S_mo_209079

theorem OMA.solution : type_of% @OMA.S_mo_209079.main := by
  intro K _ _ n I
  exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I
