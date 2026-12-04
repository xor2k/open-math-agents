import OMAStatements.S_mo_496234

open OMA.S_mo_496234

theorem OMA.solution : type_of% @OMA.S_mo_496234.main := by
  intro n m C f hf
  exact hf.ae_differentiableAt
