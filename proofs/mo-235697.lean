import OMAStatements.S_mo_235697

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro c r h1 h2
  linarith [abs_le.mp h1, abs_le.mp h2]
