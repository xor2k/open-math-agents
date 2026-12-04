import OMAStatements.S_oeis_a387201
open OMA.S_oeis_a387201

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387201.main := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · rfl
  · decide +kernel
