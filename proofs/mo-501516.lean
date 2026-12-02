import OMAStatements.S_mo_501516

theorem OMA.solution : type_of% @OMA.S_mo_501516.main := by
  intro E F _ _ _ _ _ _ f hf
  exact f.isOpenMap hf
