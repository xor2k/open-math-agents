import OMAStatements.S_mo_232456

theorem OMA.solution : type_of% @OMA.S_mo_232456.main := by
  intro f hf
  exact hf.ae_differentiableAt
