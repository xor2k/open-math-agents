import OMAStatements.S_mo_246977

theorem OMA.solution : type_of% @OMA.S_mo_246977.main := by
  intro R _ f g hf hg
  exact hf.mul hg
