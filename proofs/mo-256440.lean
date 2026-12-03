import OMAStatements.S_mo_256440

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := by
  intro n k A
  constructor
  · exact geom_sum_mul A (k + 1)
  · exact mul_geom_sum A (k + 1)
