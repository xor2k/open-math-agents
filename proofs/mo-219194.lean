import OMAStatements.S_mo_219194

open OMA.S_mo_219194

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
