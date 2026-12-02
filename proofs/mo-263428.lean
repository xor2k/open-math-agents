import OMAStatements.S_mo_263428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263428.main := by
  have := Stirling.tendsto_stirlingSeq_sqrt_pi
  refine this.congr' ?_
  filter_upwards with n
  rfl
