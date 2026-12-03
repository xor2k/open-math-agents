import OMAStatements.S_mo_312087
import Mathlib

open OMA.S_mo_312087

theorem OMA.solution : type_of% @OMA.S_mo_312087.main := by
  intro c w R hw
  simpa using circleIntegral.integral_sub_inv_of_mem_ball hw
