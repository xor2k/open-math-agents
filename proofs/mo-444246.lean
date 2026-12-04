import OMAStatements.S_mo_444246
open OMA.S_mo_444246

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_444246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
