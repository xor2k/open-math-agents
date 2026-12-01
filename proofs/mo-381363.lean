import OMAStatements.S_mo_381363

theorem OMA.solution : type_of% @OMA.S_mo_381363.main := by
  constructor
  · exact Classical.em
  · intro ι β h
    exact ⟨fun i => Classical.choice (h i)⟩
