import OMAStatements.S_mo_344092

open OMA.S_mo_344092

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344092.main) := by
  intro h
  have he := h (!![1, 0; 0, 1] : Slice) (!![1, 0; 0, 0] : Slice)
  norm_num [mixedDiscriminant, hyperdeterminant, mixedCoefficient, Matrix.det_fin_two] at he
