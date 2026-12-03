import OMAStatements.S_mo_288056

open OMA.S_mo_288056

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_288056.main := by
  decide +kernel
