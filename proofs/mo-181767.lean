import OMAStatements.S_mo_181767

open OMA.S_mo_181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro v
    revert v
    decide
  · intro u v huv
    revert u v huv
    decide
  · intro u v hne hnadj
    revert u v hne hnadj
    decide
