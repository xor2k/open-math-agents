import OMAStatements.S_mo_467091
import Mathlib

open OMA.S_mo_467091

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_467091.main := by
  intro k
  fin_cases k <;> first
    | rfl
    | decide
    | decide +kernel
