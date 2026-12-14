import OMAStatements.S_mo_36816

theorem OMA.solution : type_of% @OMA.S_mo_36816.main := by
  intro n
  exact (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).bijective
