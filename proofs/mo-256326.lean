import OMAStatements.S_mo_256326

theorem OMA.solution : type_of% @OMA.S_mo_256326.main := fun n _ =>
  (MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).bijective
