import OMAStatements.S_mo_230512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := by
  intro R _ N U hN hcomm
  exact hcomm 1 N le_rfl le_rfl (by omega)
