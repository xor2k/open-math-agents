import OMAStatements.S_mo_242219

open OMA.S_mo_242219

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_242219.main := by
  decide +kernel
