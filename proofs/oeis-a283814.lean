import OMAStatements.S_oeis_a283814

open OMA.S_oeis_a283814

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283814.main := by
  intro k hk
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> decide
