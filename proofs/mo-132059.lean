import OMAStatements.S_mo_132059

theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  constructor
  · intro p hp n hn
    exact GaloisField.card p n hn
  · intro F hF hfin
    infer_instance
